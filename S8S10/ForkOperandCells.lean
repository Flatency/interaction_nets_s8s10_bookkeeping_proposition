import S8S10.ForkChildSearch

namespace S8S10.PortOrigin.ForkOperandCells

open Source (Addr)
open ForkChildWindow (source)
open ForkChildSearch (afterChild)
open PropagatedSocket (Socket socket wires query table)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace)

/-- The three variable occurrences of the copied argument λx.(x x)x. -/
inductive Site where
  | argument | innerArgument | head
  deriving DecidableEq, Repr

def Site.inside : Site → Addr
  | .argument => [.arg]
  | .innerArgument => [.fn,.arg]
  | .head => [.fn,.fn]

def Site.nodes : Site → Nat × Nat
  | .argument => (37,20)
  | .innerArgument => (36,26)
  | .head => (32,27)

private def branch (b : Bool) : Branch := if b then .arg else .fn

def Site.port (s : Site) (b : Bool) : Socket :=
  ⟨[[.arg,.body] ++ s.inside], [[.fn,.body,branch b]]⟩

def Site.wire (s : Site) (b : Bool) : PropagatedSocket.Wire :=
  ([branch b,.body] ++ s.inside, [branch b])

def before := FiniteSourceHistory.initial source
def afterBeta := (FiniteSourceHistory.step before []).get (by decide)

theorem root_beta : FiniteSourceHistory.step before [] = some afterBeta := (Option.some_get _).symm

/-- Recover the variable selected by the front from each principal's own
    native birth frames and RHS sockets, independently for all four ports. -/
theorem ports (s : Site) (b : Bool) :
    socket afterChild s.nodes.1 .dupPos b = some (s.port b) ∧
    socket afterChild s.nodes.2 .dupNeg b = some (s.port b) := by
  cases s <;> cases b <;> decide +kernel

/-- Root β substitutes the argument into the two different leaves of x x.
    Its marked successor records both the selected variable and its binder. -/
theorem bindings (s : Site) (b : Bool) : wires before afterBeta (s.port b) = [s.wire b] := by
  cases s <;> cases b <;> decide +kernel

theorem live (s : Site) : HistoryOracle.LiveFan afterChild s.nodes.1 s.nodes.2 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases s <;> decide +kernel

theorem closed : source.Closed := by
  simp [source,ForkChildWindow.triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

theorem reached : ∃ k, Steps (RefStep compareRequests) k (refInit allLAPP source) afterChild :=
  ReferenceDriver.repeat_prefix ..

/-- An arbitrary other native interaction may delay any one of the three
    pairs. The four cells contain exactly the lexical edges reported here;
    even an intervening fan interaction at another site is allowed. -/
theorem answer (s : Site) (later : Trace (RefFire o) fs afterChild r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ s.nodes) :
    (∀ i j, table r before afterBeta s.nodes.1 s.nodes.2 i j =
      some (if i = j then [s.wire i] else [])) ∧
    (∀ d, PreservesBinding (BindingChoice.binding (table r before afterBeta s.nodes.1 s.nodes.2)) d ↔ d = true) ∧
    query [] r s.nodes.1 s.nodes.2 = some true := by
  obtain ⟨_,pre⟩ := reached
  obtain ⟨active,kept,_,_⟩ := PropagatedSocket.delay (p := s.nodes.1) (n := s.nodes.2) later skip
    (reference_compiled_wellFormed closed pre) (live s)
  have cells (i j : Bool) : table r before afterBeta s.nodes.1 s.nodes.2 i j =
      some (if i = j then [s.wire i] else []) := by
    unfold table
    rw [(kept i).1,(kept j).2,(ports s i).1,(ports s j).2]
    change some ((wires before afterBeta (s.port i)).filter (wires before afterBeta (s.port j)).contains) = _
    rw [bindings,bindings]
    cases s <;> cases i <;> cases j <;> decide
  have selected : BindingChoice.select (table r before afterBeta s.nodes.1 s.nodes.2) = some true := by
    apply BindingChoice.select_by_occupancy true (fun i j => by simp [cells])
    intro i j
    by_cases same : i = j <;> simp [BindingChoice.binding,cells,Patch.supports_ann,same]
  have src : r.source? = some source := by
    have start := RefState.source_of_steps closed pre
    simpa only [RefState.source?,RefState.initialNet_steps later.steps] using start
  exact ⟨cells,((BindingChoice.select_eq_some_iff ..).mp selected).2,by
    simpa [query,active,guard,src,← show before = FiniteSourceHistory.initial source from rfl,root_beta]
      using selected⟩

end S8S10.PortOrigin.ForkOperandCells
