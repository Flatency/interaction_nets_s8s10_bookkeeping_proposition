import S8S10.SpreadCopyOmega
import S8S10.CopiedSubtreeWires

namespace S8S10.PortOrigin.OmegaSocketBindings

open ReferenceExamples (omega)
open FrontCopyFanHistory (compareRequests)
open SpreadCopyOmega (encounter)
open PropagatedSocket (Socket socket table query)
open Source (Addr)
open Schedule (Steps)

inductive Site where
  | bodyReturn
  | argument
  deriving DecidableEq, Repr

private def script (earlyCopy : Bool) : List Trace.Move :=
  (if earlyCopy then [⟨9,12,.lam,.dupNeg⟩] else []) ++ [⟨14,6,.dupPos,.app⟩]

def crossed := (ReferenceDriver.next compareRequests encounter).get (by decide +kernel)
def frontier (earlyCopy : Bool) := Trace.runScript crossed (script earlyCopy)

private theorem join (a : Steps R k x y) (b : Steps R l y z) : Steps R (k+l) x z := by
  induction a with
  | nil => simpa using b
  | cons edge _ ih => simpa [Nat.succ_add] using Steps.cons edge (ih b)

theorem reached (e : Bool) : Steps (RefStep compareRequests) (4 + (script e).length)
    (refInit (fun _ => true) omega) (frontier e) := by
  have comm : ReferenceDriver.next compareRequests encounter = some crossed := (Option.some_get _).symm
  exact join ((SpreadCopyOmega.reached compareRequests).snoc (ReferenceDriver.next_step comm))
    (Trace.script_reachable compareRequests crossed _ (by cases e <;> decide +kernel))

/-- These numbers instantiate the two schedules only. The socket reader
    uses the RHS wiring and the two histories of each individual port. -/
def Site.nodes (s : Site) (earlyCopy : Bool) : Nat × Nat :=
  let base := if earlyCopy then 20 else 16
  match s with
  | .bodyReturn => (base+3,11)
  | .argument => (15,base+2)

private def branch (b : Bool) : Branch := if b then .arg else .fn
def Site.focus : Site → Addr
  | .bodyReturn => [.arg,.body]
  | .argument => [.arg,.body,.arg]

def Site.expected (s : Site) (b : Bool) : Socket :=
  ⟨[s.focus],[[.fn,.body,branch b]]⟩

def Site.bindings (s : Site) (b : Bool) : List PropagatedSocket.Wire :=
  let lam : Addr := [branch b]
  match s with
  | .bodyReturn => [(lam ++ [.body,.fn],lam),(lam ++ [.body,.arg],lam)]
  | .argument => [(lam ++ [.body,.arg],lam)]

def before := FiniteSourceHistory.initial omega
def afterBeta := (FiniteSourceHistory.step before []).get (by decide +kernel)
theorem source_beta : FiniteSourceHistory.step before [] = some afterBeta := (Option.some_get _).symm

theorem sockets (s : Site) (e b : Bool) :
    socket (frontier e) (s.nodes e).1 .dupPos b = some (s.expected b) ∧
    socket (frontier e) (s.nodes e).2 .dupNeg b = some (s.expected b) := by
  cases s <;> cases e <;> cases b <;> decide +kernel

theorem source_wires (s : Site) (b : Bool) :
    PropagatedSocket.wires before afterBeta (s.expected b) = s.bindings b := by
  cases s <;> cases b <;> decide +kernel

private def body := CompiledForkBeta.stamp [.fn,.body] (.app (.var 0) (.var 0))
private def arg := CompiledForkBeta.stamp [.arg] ReferenceExamples.dupTerm
private def Site.part : Site → Addr
  | .bodyReturn => [.body]
  | .argument => [.body,.arg]

private def Site.copy (s : Site) (b : Bool) : CopiedSubtreeWires.Copy body arg where
  use := [branch b]
  object := s.part
  variableMark := ⟨[.fn,.body,branch b],[]⟩
  objectMark := ⟨s.focus,[]⟩
  bound := by cases b <;> rfl
  atUse := by cases b <;> rfl
  focus := by cases s <;> rfl

/-- Resolve both ports using the bound right-hand x below the focus.
    Different dynamic calls have disjoint subtrees by the source lemma. -/
theorem occupied (s : Site) (i j : Bool) :
    (∃ w, w ∈ (PropagatedSocket.wires before afterBeta (s.expected i)).filter
      (PropagatedSocket.wires before afterBeta (s.expected j)).contains) ↔ i = j := by
  have redex : RepeatedLocalHistory.subtree before [] = some
      (.app ⟨[],[]⟩ (.lam ⟨[.fn],[]⟩ body) arg) := rfl
  have owns : CopiedSourceBinder.Owns arg.erase [] [.arg] := ⟨_,rfl,rfl⟩
  have atVar : RepeatedSource.markAt arg [Branch.body,.arg] = some ⟨[.arg,.body,.arg],[]⟩ := rfl
  have present (b : Bool) : (s.copy b).object <+: [] ++ .body :: [Branch.arg] := by
    change s.part <+: [Branch.body,.arg]
    cases s <;> decide
  have eq := CopiedSubtreeWires.occupied_iff (FiniteSourceHistory.Reach.refl before) source_beta redex
    (s.copy i) (s.copy j) owns atVar (present i) (present j)
  have origin (b : Bool) : (s.copy b).socket [] = s.expected b := by cases s <;> rfl
  rw [origin,origin] at eq
  refine eq.trans ?_
  change [branch i] = [branch j] ↔ i = j
  cases i <;> cases j <;> decide

private theorem live (s : Site) (e : Bool) :
    HistoryOracle.LiveFan (frontier e) (s.nodes e).1 (s.nodes e).2 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases s <;> cases e <;> decide +kernel

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- After either birth order, any other interaction can intervene. This
    includes contracting the other pair at the frontier. Compute the two
    source sockets independently, determine the unique supported patch,
    and replay every finite fan-free physical continuation from its successor. -/
theorem crossing (s : Site) (e : Bool)
    (later : Schedule.Trace (RefFire compareRequests) fs (frontier e) r)
    (skipPair : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ s.nodes e) :
    let p := (s.nodes e).1
    let n := (s.nodes e).2
    (∀ i j, table r before afterBeta p n i j = some (if i = j then s.bindings i else [])) ∧
    (∀ d, PreservesBinding (BindingChoice.binding (table r before afterBeta p n)) d ↔ d = true) ∧
    query [] r p n = some true ∧
    NestedSpreadReplay.Crosses r p n true (fun fallback x a b => (query [] x a b).getD (fallback x a b)) := by
  dsimp only
  have pre := reached e
  have path := join pre later.steps
  obtain ⟨still,ports,_,physical⟩ := PropagatedSocket.delay (p := (s.nodes e).1) (n := (s.nodes e).2)
    later skipPair (reference_compiled_wellFormed closed pre) (live s e)
  have cells (i j : Bool) : table r before afterBeta (s.nodes e).1 (s.nodes e).2 i j =
      some (if i = j then s.bindings i else []) := by
    unfold table
    rw [(ports i).1,(ports j).2,(sockets s e i).1,(sockets s e j).2]
    change some ((PropagatedSocket.wires before afterBeta (s.expected i)).filter
      (PropagatedSocket.wires before afterBeta (s.expected j)).contains) = _
    rw [source_wires,source_wires]
    cases s <;> cases i <;> cases j <;> decide
  have choice : BindingChoice.select (table r before afterBeta (s.nodes e).1 (s.nodes e).2) = some true := by
    apply BindingChoice.select_by_occupancy true (fun i j => by simp [cells])
    intro i j
    unfold BindingChoice.binding table
    rw [(ports i).1,(ports j).2,(sockets s e i).1,(sockets s e j).2]
    change (!((PropagatedSocket.wires before afterBeta (s.expected i)).filter
      (PropagatedSocket.wires before afterBeta (s.expected j)).contains).isEmpty) = true ↔ _
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,occupied,Patch.supports_ann]
    simp
  have answer : query [] r (s.nodes e).1 (s.nodes e).2 = some true := by
    simpa [query,still,guard,RefState.source_of_steps closed path,
      ← show before = FiniteSourceHistory.initial omega from rfl,source_beta] using choice
  have base : FrontCopyReplay.oracle (frontier e) (s.nodes e).1 (s.nodes e).2 = true := by
    cases s <;> cases e <;> decide +kernel
  exact ⟨cells,((BindingChoice.select_eq_some_iff ..).mp choice).2,answer,
    NestedSpreadReplay.cross_of_answer closed path still ((FrontCopyFanHistory.compare_eq closed path still).trans
      (physical.trans base)) (fun _ => by simp [answer])⟩

end S8S10.PortOrigin.OmegaSocketBindings
