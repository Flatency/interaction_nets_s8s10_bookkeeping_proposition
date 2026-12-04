import S8S10.MixedOpenPorts
import S8S10.MixedCopyCoordinates

namespace S8S10.PortOrigin.MixedOpenSourceWires

open Source (Addr)
open Development (Marked)
open MixedOpenPorts (Socket Hit context atPath acrossDemand)
open MixedLateBinding (binderPath varPath)
open MixedCopyCoordinates (tree axes rowAt coordinates)

structure Wire where
  binder : Addr
  variableAt : Addr
  positive : Endpoint
  negative : Endpoint
  deriving DecidableEq, Repr

/-- The index is read directly from the source variable. Its lambda must
    appear at that index in the occurrence's environment, with precisely
    the lambda's enclosing environment below it. The two pin numbers are
    obtained by crossing the demand cells in the cut-open erased graph. -/
private def link (binder variableAt : Addr) (index : Nat) (lamHit varHit : Hit) : Option Wire := do
  let .lam id := lamHit.head | none
  let .boundary sink := varHit.head | none
  guard (varHit.env[index]? == some id && varHit.env.drop (index+1) == lamHit.env)
  return ⟨binder,variableAt,← acrossDemand context .nfrcPos (.port id 1),
    ← acrossDemand context .nfrcNeg sink⟩

private def fromVariable (source : Term) (path : Addr) : Option (List Wire) := do
  let some (.var index) := Source.subtermAt source path | return []
  let some binder := Source.binderAt source path | return []
  let bs ← atPath binder
  let vs ← atPath path
  return bs.flatMap fun b => vs.filterMap (link binder path index b)

/-- Enumerate the entire marked source tree. All routing candidates come
    from the erased graph with this meeting removed. Neither the request
    labels nor a pairing choice enter the enumeration. -/
def wires (source : Marked) : Option (List Wire) := do
  return (← (FiniteSourceHistory.addresses source).mapM (fromVariable source.erase)).flatten

def probe (source : Marked) (i j : Bool) : Option (List Wire) :=
  (wires source).map fun ws => ws.filter fun w =>
    w.positive == (Socket.positive i).endpoint && w.negative == (Socket.negative j).endpoint

private theorem addresses_congr {s t : Marked} (same : s.erase = t.erase) :
    FiniteSourceHistory.addresses s = FiniteSourceHistory.addresses t := by
  induction s generalizing t with
  | var _ _ => cases t <;> simp_all [Marked.erase,FiniteSourceHistory.addresses]
  | lam _ b ih =>
    cases t <;> simp_all [Marked.erase,FiniteSourceHistory.addresses]
    rw [ih rfl]
  | app _ f x ihf ihx =>
    cases t <;> simp_all [Marked.erase,FiniteSourceHistory.addresses]
    rw [ihf rfl,ihx rfl]

/-- For this fixed cut-open physical graph, changing the source marking
    preserves the list of wires in order, including multiplicities. -/
theorem wires_congr {s t : Marked} (same : s.erase = t.erase) : wires s = wires t := by
  simp only [wires,addresses_congr same,same]

theorem probe_congr {s t : Marked} (same : s.erase = t.erase) : probe s = probe t := by
  funext i j
  simp only [probe,wires_congr same]

def witness (row col : Bool) : Wire :=
  ⟨binderPath row,varPath row col,(Socket.positive row).endpoint,(Socket.negative col).endpoint⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual_cells (leftFirst row col : Bool) :
    fromVariable (tree leftFirst).erase (varPath row col) = some [witness row col] := by
  have var : Source.subtermAt (tree leftFirst).erase (varPath row col) = some (.var 0) := by
    cases leftFirst <;> cases row <;> cases col <;> decide +kernel
  have binding : Source.binderAt (tree leftFirst).erase (varPath row col) = some (binderPath row) := by
    cases leftFirst <;> cases row <;> cases col <;> decide +kernel
  simp only [fromVariable,var,binding,MixedOpenPorts.binder_candidates,MixedOpenPorts.variable_candidates]
  simp [List.filterMap,link,guard,MixedOpenPorts.binder_socket,MixedOpenPorts.variable_socket,witness]

/-- Every syntax address has been tested, including the occurrences bound
    at the root. Exactly four of them reach the two sides of this cut. -/
theorem all_wires (leftFirst : Bool) :
    wires (tree leftFirst) = some [witness false false,witness false true,witness true false,witness true true] := by
  cases leftFirst <;> decide +kernel

theorem four_cells (leftFirst row col : Bool) :
    probe (tree leftFirst) row col = some [witness row col] := by
  rw [probe,all_wires]
  cases row <;> cases col <;> rfl

/-- The witness from each physical socket pair has the indicated
    coordinates when decoded independently from the source copy history. -/
theorem decoded (leftFirst row col : Bool) (member : w ∈ (probe (tree leftFirst) row col).getD []) :
    coordinates (tree leftFirst) w.variableAt = some (row,col) ∧
    rowAt (tree leftFirst) w.binder = some row ∧
    Source.binderAt (tree leftFirst).erase w.variableAt = some w.binder := by
  rw [four_cells] at member
  obtain rfl : w = witness row col := by simpa using member
  obtain ⟨r,v⟩ := MixedCopyCoordinates.source_coordinates leftFirst row col
  exact ⟨v,r,(MixedCopyCoordinates.binding_iff_row leftFirst row col row).mpr (by rw [v,r]; rfl)⟩

/-- Classification for this particular exterior observation and either
    recorded finite source history. -/
theorem select_comm (leftFirst : Bool) : BindingChoice.select (probe (tree leftFirst)) = some false := by
  apply BindingChoice.select_by_occupancy
  · intro i j; rw [four_cells]; rfl
  · intro i j; simp [BindingChoice.binding,four_cells,Patch.supports_comm]

theorem preserves_iff_comm (leftFirst choice : Bool) :
    PreservesBinding (BindingChoice.binding (probe (tree leftFirst))) choice ↔ choice = false :=
  ((BindingChoice.select_eq_some_iff ..).mp (select_comm leftFirst)).2 choice

/-- Covers every marking of the same syntax, without selecting a beta
    derivation or comparing the copy histories attached to its nodes. -/
theorem full_observation_of_erasure (same : t.erase = MixedGroupedCounterexample.nf) :
    wires t = some [witness false false,witness false true,witness true false,witness true true] ∧
    (∀ i j, probe t i j = some [witness i j]) ∧ BindingChoice.select (probe t) = some false ∧
    ∀ choice, PreservesBinding (BindingChoice.binding (probe t)) choice ↔ choice = false := by
  have agrees : t.erase = (tree false).erase := same.trans MixedLateBinding.source_development.2.symm
  rw [wires_congr agrees,probe_congr agrees]
  exact ⟨all_wires false,four_cells false,select_comm false,preserves_iff_comm false⟩

/-- Any finite legal expansion of this closed input that reaches normal
    syntax yields the same four witnesses and the same unique choice. -/
theorem full_observation_of_development
    (run : FiniteSourceHistory.run (FiniteSourceHistory.initial MixedGroupedCounterexample.source) moves = some t)
    (normal : t.erase.normal = true) :
    wires t = some [witness false false,witness false true,witness true false,witness true true] ∧
    (∀ i j, probe t i j = some [witness i j]) ∧ BindingChoice.select (probe t) = some false ∧
    ∀ choice, PreservesBinding (BindingChoice.binding (probe t)) choice ↔ choice = false := by
  have reduction := (FiniteSourceHistory.reach_of_run run).erase
  rw [FiniteSourceHistory.initial_erase] at reduction
  exact full_observation_of_erasure ((show MixedGroupedCounterexample.source.NormalFormOf t.erase from
    ⟨reduction,normal⟩).unique MixedGroupedCounterexample.normalizes)

end S8S10.PortOrigin.MixedOpenSourceWires
