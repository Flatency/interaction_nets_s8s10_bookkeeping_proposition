import S8S10.ErasedOmegaCertificate
import S8S10.ProducerBindingTransport
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.ErasedEagerSockets

open ErasedOmegaCertificate (source closed)
open OmegaSocketBindings (Site)
open SocketCausality (Tree)
open Source (Addr)
open FrontCopyFanHistory (compareRequests)
open ProducerBindingTransport (Key key)

/-- Embed the original application, lambda and the two addresses of every
    compiler fork into a surrounding term. All native output slots stay fixed. -/
def qualify (cut : Addr) : Tree → Tree
  | .input (.application a) => .input (.application (cut ++ a))
  | .input (.lambda a) => .input (.lambda (cut ++ a))
  | .input (.fork a b) => .input (.fork (cut ++ a) (cut ++ b))
  | .output a slot l r => .output a slot (qualify cut l) (qualify cut r)

def producers (s : Site) : Key :=
  let k := OmegaSocketCoverage.producers s
  (qualify [.arg] k.1,qualify [.arg] k.2)

def locate (r : RefState) (p n : Nat) : Option Site := do
  guard (r.source? == some source)
  let k ← key r p n
  [Site.bodyReturn,.argument].find? (fun s => k == producers s)

/-- The two endpoint histories choose a socket shape. Its answer is then
    computed from the marked beta successor at the argument of the eraser. -/
def query (r : RefState) (p n : Nat) : Option Bool := do
  let _ ← locate r p n
  PropagatedSocket.query [.arg] r p n

def before := FiniteSourceHistory.initial source
def afterBeta := (FiniteSourceHistory.step before [.arg]).get (by decide)

def expected (s : Site) (i : Bool) : PropagatedSocket.Socket :=
  let port := s.expected i
  ⟨port.focus.map (.arg :: ·),port.uses.map (.arg :: ·)⟩

def bindings (s : Site) (i : Bool) : List PropagatedSocket.Wire :=
  (s.bindings i).map (fun (v,b) => (.arg :: v,.arg :: b))

theorem located (hit : locate r p n = some s) :
    r.source? = some source ∧ key r p n = some (producers s) := by
  unfold locate at hit
  by_cases src : r.source? = some source
  · obtain ⟨k,named,site⟩ := Option.bind_eq_some_iff.mp
      (show (key r p n).bind _ = some s by simpa [src,guard] using hit)
    have eq : k = producers s := beq_iff_eq.mp (List.find?_some (p := fun a => k == producers a) site)
    exact ⟨src,eq ▸ named⟩
  · simp [src,guard,failure] at hit

private def feasible (g : Net Tag) (s : Site) :=
  SocketCausality.feasible g (producers s).1 .dupPos && SocketCausality.feasible g (producers s).2 .dupNeg

/-- These are compile-time checks on the socket labels and the two records
    propagated from the compiled seed. No scheduled native states are inputs. -/
private def seedCheck (g : Net Tag) (s : Site) : Bool :=
  let record := SocketCausality.physical g (FrontCopySeed.seed ⟨g,[]⟩)
  ((GroupedRequestOrigins.decision .dupPos .dupNeg (record (producers s).1)
    (record (producers s).2)).getD false) && ([false,true].all fun i =>
      SocketCausality.socket g (producers s).1 i == some (expected s i) &&
      SocketCausality.socket g (producers s).2 i == some (expected s i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (AffinePlacements.markings source).all (fun m =>
    let g := compileRoot (AffinePlacements.place m) source
    [Site.bodyReturn,.argument].all (fun s => !feasible g s || seedCheck g s)) = true := by decide +kernel

private theorem seed_ok (A : Placement) (s : Site) (yes : feasible (compileRoot A source) s = true) :
    seedCheck (compileRoot A source) s = true := by
  obtain ⟨m,mem,same⟩ := AffinePlacements.covers source A
  have marks := List.all_eq_true.mp checked m mem
  have member : s ∈ [Site.bodyReturn,.argument] := by cases s <;> simp
  have site := List.all_eq_true.mp marks s member
  simpa [same,yes] using site

private theorem cell (s : Site) (i j : Bool) :
    (PropagatedSocket.wires before afterBeta (expected s i)).filter
      (PropagatedSocket.wires before afterBeta (expected s j)).contains =
      (if i = j then bindings s i else []) := by cases s <;> cases i <;> cases j <;> decide

/-- Any reachable contact on any placement with these two producer trees
    has the displayed lexical wire lists. Both cases read the argument beta.
    The body-return socket includes both bound variables of its copied D,
    while the application-argument socket includes its right variable. -/
theorem observed (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (hit : locate r p n = some s) :
    (∀ i j, PropagatedSocket.table r before afterBeta p n i j =
      some (if i = j then bindings s i else [])) ∧
      query r p n = some true ∧ compareRequests r p n = true := by
  obtain ⟨src,named⟩ := located hit
  obtain rfl := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans src)
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp named
  have base := RefState.initialNet_of_steps pre
  have ok : seedCheck r.initialNet s = true := by
    have feasible_ : feasible r.initialNet s = true := Bool.and_eq_true_iff.mpr
      ⟨SocketCausality.feasible_of_extract pos,SocketCausality.feasible_of_extract neg⟩
    rw [base] at feasible_ ⊢
    exact seed_ok A s feasible_
  obtain ⟨physical,ports⟩ := Bool.and_eq_true_iff.mp ok
  have pins (i : Bool) :
      PropagatedSocket.socket r p .dupPos i = some (expected s i) ∧
      PropagatedSocket.socket r n .dupNeg i = some (expected s i) := by
    have bit : i ∈ [false,true] := by cases i <;> decide
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ports i bit)
    exact ⟨SocketCausality.direct pos (beq_iff_eq.mp left),SocketCausality.direct neg (beq_iff_eq.mp right)⟩
  have cells (i j : Bool) : PropagatedSocket.table r before afterBeta p n i j =
      some (if i = j then bindings s i else []) := by simp [PropagatedSocket.table,(pins i).1,(pins j).2,cell]
  have choice : BindingChoice.select (PropagatedSocket.table r before afterBeta p n) = some true := by
    apply BindingChoice.select_by_occupancy true (fun i j => by simp [cells])
    intro i j
    simp only [BindingChoice.binding,cells,Patch.supports_ann]
    cases s <;> cases i <;> cases j <;> decide
  refine ⟨cells,?_,?_⟩
  · simpa [query,hit,PropagatedSocket.query,live,src,← show before = FiniteSourceHistory.initial source from rfl,
      show FiniteSourceHistory.step before [.arg] = some afterBeta from rfl] using choice
  · have common : r.initialNet = (⟨r.initialNet,[]⟩ : RefState).initialNet := rfl
    rw [FrontCopyFanHistory.compare_eq closed pre live,FrontCopyReplay.oracle,
      SocketCausality.records pos,SocketCausality.records neg,FrontCopySeed.seed_congr common]
    exact physical

theorem sound : SourceWindowExtension.Sound query := by
  intro A t k r p n b ct pre live answer
  cases hit : locate r p n with
  | none => simp [query,hit] at answer
  | some s =>
    obtain ⟨_,read,bit⟩ := observed ct pre live hit
    exact bit.trans (Option.some.inj (read.symm.trans answer))

def placement (outer : Bool) : Placement :=
  fun p => (outer && p == []) || p == [.arg] || p == [.arg,.arg,.body]

def depth (outer : Bool) (s : Site) : Nat := (if outer then 10 else 11) + (if s = .argument then 1 else 0)
def frontier (outer : Bool) (s : Site) :=
  Nat.repeat (ReferenceDriver.tick compareRequests) (depth outer s) (refInit (placement outer) source)

def handles : Bool → Site → Nat × Nat
  | false,.bodyReturn => (32,20)
  | false,.argument => (28,31)
  | true,.bodyReturn => (30,18)
  | true,.argument => (26,29)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem examples (outer : Bool) (s : Site) :
    let r := frontier outer s
    let (p,n) := handles outer s
    locate r p n = some s ∧ query r p n = some true := by cases outer <;> cases s <;> decide +kernel

end S8S10.PortOrigin.ErasedEagerSockets
