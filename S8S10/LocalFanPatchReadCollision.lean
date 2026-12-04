import S8S10.LocalFanPatchRefinement
import S8S10.LineageRootObservation
import S8S10.TerminalObservation

namespace S8S10.PortOrigin.LocalFanPatchReadCollision

open LocalFanPatch
open InterleavedErasureCollision (rows columns rowsEnd columnsEnd rowsNF columnsNF)
open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open SourceTableSemantics (Fires Compatible)

def term (side : Bool) := if side then columns else rows
def last (side : Bool) := if side then columnsEnd else rowsEnd
abbrev eager : Placement := fun _ => true

theorem closed (s : Bool) : (term s).Closed := by
  cases s <;> first | exact InterleavedErasureCollision.sources.1 | exact InterleavedErasureCollision.sources.2.1

private theorem run (s : Bool) (o : Oracle) :
    Trace (RefFire o) (last s).past.reverse (refInit eager (term s)) (last s) ∧
    ReferenceCertificate.stopped (last s).net = true := by
  obtain ⟨rr,hr,rc,hc⟩ := InterleavedErasureCollision.reference_runs o
  have traceOf {t z} (pre : Steps (RefStep o) 19 (refInit eager t) z) :
      Trace (RefFire o) z.past.reverse (refInit eager t) z := by
    obtain ⟨fs,path,_⟩ := pre.labels
    have hist : z.past = fs.reverse ++ [] := FixedReference.past_of_trace path
    simpa [hist] using path
  cases s
  · exact ⟨traceOf rr,(ReferenceCertificate.stopped_iff ..).mpr hr⟩
  · exact ⟨traceOf rc,(ReferenceCertificate.stopped_iff ..).mpr hc⟩

set_option maxRecDepth 100000 in
private theorem quiet (s : Bool) :
    ((last s).past.all fun f => f.action.pairing.isNone) = true ∧
    TraceSourceJoin.contacts [] (last s).past.reverse = [] := by
  cases s <;> constructor <;> rfl

private theorem source_run (S : SourceTableSemantics.Reader) (s : Bool) :
    Trace (Fires S (term s)) (last s).past.reverse (refInit eager (term s)) (last s) := by
  apply SourceTableSemantics.realize (run s compareRequests).1
  intro c mem
  simp [refInit,(quiet s).2] at mem

/-- At every finite prefix under any scheduler and any oracle there is
    no waiting fan pair, even one that has not fired yet. -/
theorem no_waiting_pair (s : Bool) (pre : Steps (RefStep o) k (refInit eager (term s)) r) :
    ¬ HistoryOracle.LiveFan r p n := by
  obtain ⟨_,path,_⟩ := pre.labels
  obtain ⟨known,stop⟩ := run s (FixedReference.oracle false)
  exact (FanFreeDescent.no_exposed (compileRoot_wellFormed eager _ (closed s)) known
    ((ReferenceCertificate.stopped_iff ..).mp stop) (fun f mem => Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp (quiet s).1 f (List.mem_reverse.mp mem))) path).2.2 p n

private theorem native_prefix (s : Bool) {o : Oracle}
    (pre : Steps (RefStep o) k (refInit eager (term s)) u)
    (path : Trace (Fires S (term s)) fs u z) : Trace (RefFire o) fs u z := by
  induction path generalizing k with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨_,raw⟩ := head.1
    have step := SourcePrefixReplay.switch_step (other := o) raw (fun _ bit =>
      (no_waiting_pair s pre (SourcePrefixReplay.fan_active raw bit)).elim)
    exact .cons step (ih (pre.snoc ⟨_,step⟩))

/-- Even the reader with no windows suffices: every source-justified prefix
    reaches a state in which there is no pair to classify. -/
theorem exact_decisions (K : Policy R) (S : SourceTableSemantics.Reader) (s : Bool) :
    SourceDecisionView.Exact S (fun A t => A = eager ∧ t = term s) (view K) (decision K) := by
  rintro ⟨_,_,⟨rfl,rfl⟩,_,_,_,_,path,live⟩ _
  exact (no_waiting_pair s (native_prefix s (o := compareRequests) .nil path).steps live).elim

private def unit : Policy Unit := ⟨fun _ => (),fun _ _ => false,fun _ _ _ => none⟩

private theorem uniform_history (K : Policy R) (constant : ∀ i q, seeds i = some q → K.seed q = v)
    (ordinary : fs.all (fun f : Frame => f.action.pairing.isNone) = true) (i : Nat) :
    history K seeds fs i = (history unit seeds fs i).map (fun _ => v) := by
  induction fs generalizing i with
  | nil =>
    cases h : seeds i with
    | none => simp [history,h]
    | some q => simp [history,h,constant i q h,unit]
  | cons f fs ih =>
    obtain ⟨off,tail⟩ := Bool.and_eq_true_iff.mp ordinary
    have none := Option.isNone_iff_eq_none.mp off
    simp only [history,advance,newborn,none]
    split <;> split <;> simp [ih tail]
    split <;> simp

set_option maxRecDepth 100000 in
private theorem marked (s : Bool) : (last s).net.nodes.all (fun (i,a) =>
    !(a == .dupPos || a == .dupNeg) || (records unit (last s) i).isSome) = true := by
  cases s <;> decide +kernel

private def color (v : R) (a : Tag) : Node R := .core a (mask a (some v))

/-- All forks of the two compiled inputs split two singleton use groups.
    Recover their original seeds from the actual terminal histories. -/
private theorem singleton_groups (s : Bool) (hit : input (last s) i = some q) :
    q.left.length = 1 ∧ q.right.length = 1 := by
  have path := (run s compareRequests).1.steps
  have same : input (last s) i = SourceForkRequests.lookup eager (term s) i := by
    rw [input,SourcePlacementRecovery.fork_of_steps (closed s) path i]; rfl
  have found := same.symm.trans hit
  have mem := (SourceForkRequests.domain eager (term s) i).mp (found ▸ rfl)
  have all : (compileRoot eager (term s)).nodes.all (fun (id,_) =>
      (SourceForkRequests.lookup eager (term s) id).all fun req => req.left.length == 1 && req.right.length == 1) = true := by
    cases s <;> decide +kernel
  simpa [found] using List.all_eq_true.mp all _ mem

def UniformOnSingletons (K : Policy R) (v : R) :=
  ∀ q : SourceForkRequests.Request, q.left.length = 1 → q.right.length = 1 → K.seed q = v

private theorem uniform_net (K : Policy R) (constant : UniformOnSingletons K v) (s : Bool) :
    LocalFanPatch.decode K (last s) = (last s).net.mapLabels (color v) := by
  unfold LocalFanPatch.decode decorate Net.mapLabels
  congr 1
  apply List.map_congr_left
  rintro ⟨i,a⟩ mem
  have hit := List.all_eq_true.mp (marked s) _ mem
  have label := uniform_history K (seeds := input (last s))
    (fun _ q hit => constant q (singleton_groups s hit).1 (singleton_groups s hit).2) (quiet s).1 i
  change records K (last s) i = (records unit (last s) i).map (fun _ => v) at label
  by_cases fan : a = .dupPos ∨ a = .dupNeg
  · have present : (records unit (last s) i).isSome = true := by
      rcases fan with rfl | rfl <;> simpa using hit
    obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp present
    simp [color,label,eq]
  · simp [color,mask,fan]

/-- A common seed on singleton splits discards the distinction between the
    two programs even on the labelled graph. The COMM update is arbitrary. -/
theorem same_graph (K : Policy R) (constant : UniformOnSingletons K v) :
    graphOf (LocalFanPatch.decode K rowsEnd) = graphOf (LocalFanPatch.decode K columnsEnd) := by
  change graphOf (LocalFanPatch.decode K (last false)) = graphOf (LocalFanPatch.decode K (last true))
  rw [uniform_net K constant false,uniform_net K constant true]
  exact congrArg (Graph.mapLabels (color v)) InterleavedErasureCollision.bare_iso

/-- No observation of the retained physical graph, even a relation, can
    agree with the lexical reference at these two strict terminal prefixes. -/
theorem no_reads (K : Policy R) (constant : UniformOnSingletons K v)
    (S : SourceTableSemantics.Reader) (observe : Observer (Option R) Empty) :
    ¬ Reads K S observe LineageRootObservation.observation := by
  intro reads
  have left := reads (closed false) (source_run S false) (run false compareRequests).2 rowsNF
  have right := reads (closed true) (source_run S true) (run true compareRequests).2 rowsNF
  change observe (graphOf (LocalFanPatch.decode K rowsEnd)) rowsNF ↔ _ at left
  change observe (graphOf (LocalFanPatch.decode K columnsEnd)) rowsNF ↔ _ at right
  have seen := left.mpr LineageRootObservation.collision_reads.1
  rw [same_graph K constant] at seen
  exact InterleavedErasureCollision.different_nf
    (LineageRootObservation.observation.unique (right.mp seen) LineageRootObservation.collision_reads.2)

/-- This subclass fails the public problem for every choice of oracle,
    observer, interpretation and cost bound. Both physical runs are real
    whole-net halts and the reference is required to be UTLC-sound. -/
theorem no_spec (K : Policy R) (constant : UniformOnSingletons K v) {observe : Observer (Option R) Empty} :
    ¬ MeetsSpec meaning o (implementation K) I observe F obs := by
  intro met
  have end_ (s) := physical_halt K (closed s) (run s (oracle K)).1
    ((ReferenceCertificate.stopped_iff ..).mp (run s (oracle K)).2)
  obtain ⟨_,lrep,left,lhalt⟩ := end_ false
  obtain ⟨_,rrep,right,rhalt⟩ := end_ true
  have same := lrep.trans ((same_graph K constant).trans rrep.symm)
  have bad := (met.same_physical_answers (closed false) (closed true) left lhalt right rhalt same).mp
    InterleavedErasureCollision.sources.2.2.1
  exact InterleavedErasureCollision.different_nf (bad.unique InterleavedErasureCollision.sources.2.2.2)

theorem no_spec_of_use_counts (K : Policy R) (counts : Nat → Nat → R)
    (seed : ∀ q, K.seed q = counts q.left.length q.right.length) {observe : Observer (Option R) Empty} :
    ¬ MeetsSpec meaning o (implementation K) I observe F obs := by
  apply no_spec K (v := counts 1 1)
  intro q l r
  rw [seed,l,r]

/-- The first use on the right of the compiled split ends at the function
    of an application in callBoth, at the argument in the self-application.
    Only this lexical bit is written at each fork. -/
def bitPolicy : Policy Bool :=
  ⟨fun q => q.cut.getLast? == some .fn,fun p n => p == n,fun _ _ _ => none⟩

/-- Embed the two possible keys into the existing quotient-invariant stack
    reader. Its key lookup uses just the owner and cut fields. -/
private def stackKey (b : Bool) : GroupedRequestOrigins.Label :=
  .fork ⟨.source [],[if b then .fn else .arg],⟨[],[]⟩⟩

private def stackNode : Node Bool → GroupedRequestMachine.Node
  | .core a bit => .core a (bit.map stackKey)
  | .manager _ m => nomatch m

def bitRead : Observer (Option Bool) Empty := fun g => GroupedKeyedObservation.Reads (Graph.mapLabels stackNode g)

/-- Read the bit stored at this physical node, using the presented graph alone. -/
def residentBit (raw : Net (Node Bool)) (n : Nat) : Option Bool := do
  let .core _ bit ← raw.nodes.lookup n | none
  bit

theorem bit_cursor {raw : Net (Node Bool)} (seen : bitRead (graphOf raw) v) :
    ∃ k, LineageRootObservation.read (raw.mapLabels eraseNode) (residentBit raw) k
      ⟨[],fun _ => [],.pin 0⟩ = some v := by
  let key (b : Bool) : GroupedStackOrder.Key := (.source [],[if b then .fn else .arg])
  have inj : Function.Injective key := by intro a b h; cases a <;> cases b <;> cases h <;> rfl
  have lookup (ns : List (Nat × Node Bool)) (n : Nat) :
      (ns.map (fun x => (x.1,stackNode x.2))).lookup n = (ns.lookup n).map stackNode := by
    induction ns with
    | nil => rfl
    | cons x ns ih =>
      obtain ⟨j,y⟩ := x
      by_cases eq : n = j
      · simp [eq]
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih]
  have agree n : GroupedStackOrder.keyAt (raw.mapLabels stackNode) n = (residentBit raw n).map key := by
    simp only [GroupedStackOrder.keyAt,residentBit,Net.mapLabels,lookup]
    cases raw.nodes.lookup n with
    | none => rfl
    | some a => cases a with
      | core _ bit => cases bit <;> rfl
      | manager _ m => exact nomatch m
  have erase (a : Node Bool) : GroupedRequestMachine.eraseTag (stackNode a) = eraseNode a := by
    cases a with | core => rfl | manager _ m => exact nomatch m
  obtain ⟨k,atFuel⟩ := seen
  have physical := GroupedKeyedObservation.raw_of_some (raw := raw.mapLabels stackNode) atFuel
  have same := RootRequestAgreement.read_eq (raw.mapLabels stackNode) (residentBit raw) key inj
    (fun n _ => agree n) k [] (fun _ => []) (fun _ => []) (.pin 0) (fun _ => rfl)
  exact ⟨k,by simpa only [GroupedRequestMachine.erase,Net.mapLabels,List.map_map,
    Function.comp_def,erase] using same.trans physical⟩

def normal (s : Bool) := if s then columnsNF else rowsNF

set_option maxRecDepth 100000 in
private theorem read_at_twelve (s : Bool) :
    GroupedKeyedObservation.atFuel (Graph.mapLabels stackNode (graphOf (LocalFanPatch.decode bitPolicy (last s)))) 12 =
      some (normal s) := by
  cases s <;> decide +kernel

/-- The single-bit lexical seed suffices for these two inputs at every
    maximal physical schedule. The physical reader receives neither the
    source term nor the reduction log. -/
theorem bit_read_all_orders (s : Bool) (runPhys : Schedule.MaximalRun (RunStep (implementation bitPolicy))
    (start _ eager (term s) (closed s)) out) :
    ∃ h, out = some (19,h) ∧ (∀ u, bitRead h.val u ↔ (term s).NormalFormOf u) ∧
      ∀ {cs}, Trace (LiveFire (implementation bitPolicy)) cs (start _ eager (term s) (closed s)) h →
        Cost.work 0 cs = 19 := by
  obtain ⟨path,stop⟩ := run s (oracle bitPolicy)
  have len : (last s).past.reverse.length = 19 := by cases s <;> rfl
  obtain ⟨h,done_,rep,paid⟩ := maximal bitPolicy (closed s) path ((ReferenceCertificate.stopped_iff ..).mp stop) runPhys
  have nf : (term s).NormalFormOf (normal s) := by
    cases s <;> first | exact InterleavedErasureCollision.sources.2.2.1 | exact InterleavedErasureCollision.sources.2.2.2
  have atRoot : bitRead h.val (normal s) := rep ▸ Exists.intro 12 (read_at_twelve s)
  refine ⟨h,len ▸ done_,fun u => ?_,fun tr => by simpa only [noManagers,len] using paid tr⟩
  exact ⟨fun other => GroupedKeyedObservation.unique atRoot other ▸ nf,fun also => nf.unique also ▸ atRoot⟩

end S8S10.PortOrigin.LocalFanPatchReadCollision
