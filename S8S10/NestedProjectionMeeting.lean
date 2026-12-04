import S8S10.SourceCoverageTrace

namespace S8S10.PortOrigin.NestedProjectionMeeting

open Schedule (Steps Trace)
open Source (Addr)
open FrontCopyFanHistory (compareRequests)

def eager : Placement := fun _ => true
def projection : Term := .lam (.lam (.var 1))
def source : Term := .app (.lam (.app (.var 0) (.var 0))) projection
def initial := refInit eager source

theorem closed : source.Closed := by simp [source,projection,Term.Closed,Term.Scoped]

def marks (outer inner : Bool) : Placement := fun path => if path.isEmpty then outer else inner

theorem canonical (A : Placement) : refInit A source = refInit (marks (A []) (A [.fn,.body])) source := by
  have ok : SourcePlacementRecovery.Agrees A (marks (A []) (A [.fn,.body])) [] source :=
    ⟨rfl,⟨rfl,trivial,trivial⟩,trivial⟩
  simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq _ _ _ _ ok]

private def exposure : List PortOrigin.Trace.Move :=
  [⟨2,1,.lam,.app⟩,⟨5,4,.lam,.dupNeg⟩,⟨8,3,.lam,.app⟩,⟨6,11,.lam,.dupNeg⟩,
   ⟨12,0,.lam,.nfrcNeg⟩]

def encounter := PortOrigin.Trace.runScript initial exposure

theorem reached (o : Oracle) : Steps (RefStep o) 5 initial encounter :=
  PortOrigin.Trace.script_reachable o initial exposure (by decide +kernel)

private def input (r : RefState) : Lineage.Input := ⟨source,.port 0 0,r.initialNet,[]⟩
private def use (b : Bool) : Addr := [.fn,.body,if b then .arg else .fn]
private def port (binder : Bool) (b : Bool) : Lineage.Port :=
  ⟨⟨if binder then [.arg] else [.arg,.body],[]⟩,if binder then .binder else .body,⟨use b,[]⟩⟩

def wire (b : Bool) : SourceWindowBinding.Wire := ⟨⟨[.arg],[use b]⟩,[.body,.body],[]⟩

/-- Select both copies from the result of the actual root beta. The paths
    name the operands of the contractum; the read resolves their de Bruijn
    indices and checks the producer at each native auxiliary socket. -/
private def refs : List ReferenceWindows.WindowAt := [⟨0,[.fn]⟩,⟨0,[.arg]⟩]

def table (moves : List Addr) (r : RefState) (p n : Nat) (i j : Bool) := do
  let pos ← Lineage.atPort (input r) ⟨r⟩ p i
  let neg ← Lineage.atPort (input r) ⟨r⟩ n j
  ReferenceWindows.readGroups r moves refs [pos] [neg]

private def portsMatch (r : RefState) (p n : Nat) :=
  [false,true].all fun b => Lineage.atPort (input r) ⟨r⟩ p b == some (port true b) &&
    Lineage.atPort (input r) ⟨r⟩ n b == some (port false b)

private def inspect (r : RefState) (m : PortOrigin.Trace.Move) : Bool :=
  !(m.a == .dupPos && m.b == .dupNeg) || (portsMatch r m.i m.j && compareRequests r m.i m.j)

private def fire (r : RefState) (m : PortOrigin.Trace.Move) : RefState :=
  ⟨contract nativeSignature r.net m.i m.j m.a m.b ((nativeRhs true m.a m.b).getD default),
    frameOf (fun _ _ _ => true) r m.i m.j m.a m.b :: r.past⟩

private def audit : Nat → RefState → Bool
  | 0,r => (First.moves r.net).isEmpty
  | k+1,r => (First.moves r.net).all fun m => inspect r m && audit k (fire r m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem marked_audit (outer inner : Bool) : audit 14 (refInit (marks outer inner) source) = true := by
  cases outer <;> cases inner <;> decide +kernel

private theorem audited (A : Placement) : audit 14 (refInit A source) = true :=
  canonical A ▸ marked_audit _ _

private theorem at_site (ok : audit fuel s = true)
    (run : Steps (RefStep (fun _ _ _ => true)) k s r) (live : HistoryOracle.LiveFan r p n) :
    portsMatch r p n = true ∧ compareRequests r p n = true := by
  induction run generalizing fuel with
  | nil =>
    have mem := (First.mem_moves _ (⟨p,n,.dupPos,.dupNeg⟩ : PortOrigin.Trace.Move)).mpr live
    cases fuel with
    | zero => simp [List.isEmpty_iff.mp ok] at mem
    | succ fuel =>
      have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)).1
      simpa [inspect] using h
  | cons edge _ ih =>
    obtain ⟨f,e⟩ := edge
    cases e with
    | @fire i j a b rhs active chosen =>
      let m : PortOrigin.Trace.Move := ⟨i,j,a,b⟩
      have mem := (First.mem_moves _ m).mpr active
      cases fuel with
      | zero => simp [List.isEmpty_iff.mp ok] at mem
      | succ fuel =>
        have child := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok m mem)).2
        simp only [fire,m,chosen,Option.getD_some] at child
        exact ih child live

private theorem transfer (pre : Steps (RefStep compareRequests) k (refInit A source) r) :
    Steps (RefStep (fun _ _ _ => true)) k (refInit A source) r := by
  obtain ⟨fs,path,len⟩ := pre.labels
  have go {s h fs'} (tr : Trace (RefFire compareRequests) fs' s h) {k'} :
      Steps (RefStep (fun _ _ _ => true)) k' (refInit A source) s → Trace (RefFire (fun _ _ _ => true)) fs' s h := by
    induction tr generalizing k' with
    | nil => exact fun _ => .nil
    | cons edge _ ih =>
      intro prior
      have step := OracleTransport.fire edge (fun _ _ _ => true)
        (fun _ _ pair => (at_site (audited A) prior pair).2.symm)
      exact .cons step (ih (prior.snoc ⟨_,step⟩))
  exact len ▸ (go path .nil).steps

theorem ports (pre : Steps (RefStep compareRequests) k (refInit A source) r) (live : HistoryOracle.LiveFan r p n) (b : Bool) :
    Lineage.atPort (input r) ⟨r⟩ p b = some (port true b) ∧ Lineage.atPort (input r) ⟨r⟩ n b = some (port false b) := by
  have h := (at_site (audited A) (transfer pre) live).1
  have mem : b ∈ [false,true] := by cases b <;> decide
  simpa using List.all_eq_true.mp h b mem

private def emitPost (_ : Development.Marked) (_ : Addr) (u : Development.Marked) := some u

private theorem read_source (src : r.source? = some source) (nonempty : moves ≠ [])
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some final) (i j : Bool) :
    ReferenceWindows.readGroups r moves refs [port true i] [port false j] =
      some (if i == j then [wire i] else []) := by
  cases moves with
  | nil => contradiction
  | cons cut rest =>
    obtain ⟨post,step,tail⟩ := Option.bind_eq_some_iff.mp legal
    have member := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,step⟩
    have cuts : FiniteSourceHistory.redexAddresses (FiniteSourceHistory.initial source) = [[]] := by decide
    obtain rfl := List.mem_singleton.mp (cuts ▸ member)
    obtain ⟨later,logged⟩ := Option.isSome_iff_exists.mp
      ((FiniteSourceHistory.log_legal (emit := emitPost) rest post).trans
        (Option.isSome_iff_exists.mpr ⟨_,tail⟩))
    have actual : post = (FiniteSourceHistory.step (FiniteSourceHistory.initial source) []).get (by decide) :=
      Option.some.inj (step.symm.trans (Option.some_get _).symm)
    have saved : FiniteSourceHistory.log emitPost (FiniteSourceHistory.initial source) ([] :: rest) =
        some (post :: later) := by
      rw [FiniteSourceHistory.log,step]
      change ((FiniteSourceHistory.log emitPost post rest).bind (fun xs => some (post :: xs))) = _
      rw [logged]
      rfl
    unfold ReferenceWindows.readGroups
    rw [src]
    change (((FiniteSourceHistory.log emitPost (FiniteSourceHistory.initial source) ([] :: rest)).bind
      (fun xs => refs.mapM (fun w => xs[w.event]?.bind (fun tree => RepeatedLocalHistory.subtree tree w.path)))).bind
      (fun ws => SourceWindowBinding.readGroups source ws [port true i] [port false j])) = _
    rw [saved]
    subst post
    cases i <;> cases j <;> rfl

/-- Two separate LAM spreads supply the endpoints. In every scheduling
    order and every nonempty legal source history the index-one occurrence
    under the inner lambda binds the outer lambda of the same copy. -/
theorem source_cells (pre : Steps (RefStep compareRequests) k (refInit A source) r) (live : HistoryOracle.LiveFan r p n)
    (nonempty : moves ≠ []) (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some final)
    (i j : Bool) : table moves r p n i j = some (if i == j then [wire i] else []) := by
  unfold table
  rw [(ports pre live i).1,(ports pre live j).2]
  exact read_source (RefState.source_of_steps closed pre) nonempty legal i j

theorem classified_all (A : Placement) (pre : Steps (RefStep compareRequests) k (refInit A source) r) (live : HistoryOracle.LiveFan r p n)
    (nonempty : moves ≠ []) (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some final) :
    BindingChoice.select (table moves r p n) = some true ∧
      (∀ d, PreservesBinding (BindingChoice.binding (table moves r p n)) d ↔ d = true) ∧ compareRequests r p n = true := by
  have unique := RepeatedEarlyMeetings.diagonal (w := fun i _ => wire i) (source_cells pre live nonempty legal)
  exact ⟨(BindingChoice.select_eq_some_iff ..).mpr unique,unique.2,(at_site (audited A) (transfer pre) live).2⟩

/-- The sixth native interaction used to be the first unsupported one.
    Its endpoints are born in separate LAM spreads. The source matrix
    resolves the very pair missed by the earlier query. -/
theorem sixth :
    HistoryOracle.LiveFan encounter 10 15 ∧
    ForkChainSpec.query HistoryOracle.witness encounter 10 15 = none ∧
    SourceCoverageTrace.firstGap [] ((frameOf compareRequests encounter 10 15 .dupPos .dupNeg ::
      encounter.past).reverse) = some 5 ∧ BindingChoice.select (table [[]] encounter 10 15) = some true := by
  have live : ActiveAt nativeSignature encounter.net 10 15 .dupPos .dupNeg := by
    unfold ActiveAt Net.HasWire
    decide +kernel
  exact ⟨live,by decide +kernel,by decide +kernel,
    (classified_all eager (reached compareRequests) live (moves := [[]]) (by decide)
      (Option.some_get (show (FiniteSourceHistory.run (FiniteSourceHistory.initial source) [[]]).isSome from by decide)).symm).1⟩

end S8S10.PortOrigin.NestedProjectionMeeting
