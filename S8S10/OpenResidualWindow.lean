import S8S10.OpenResidualSource

namespace S8S10.PortOrigin.OpenResidualWindow

open OpenLocalHistory (Exposes window wires positive negative)
open ProducerBindingTransport (Key)

/-- Search the saved source lambda for the chosen variable arm and follow
    its lexical binder. Neither principal of a representative net is needed. -/
def wire (xs : List Source.Addr) (i j : Bool) := do
  let [hit] ← wires xs (positive i) (negative j) | none
  OpenSourceTable.marks (← window xs i) hit.occurrence

def table (g : Net Tag) (pair : Key) (xs : List Source.Addr) : FanJointWitness.Cells := fun i j => do
  let (v,b) ← OpenResidualSource.coordinates g pair i j
  let leaf ← wire xs v.1 v.2
  let owner ← wire xs b.1 b.2
  return if leaf.2 = owner.2 then [(leaf.1,owner.2)] else []

/-- Agreement with the original physical occurrence is a theorem about
    independent inputs. The executable source scan has no representative IDs. -/
theorem wire_eq (seen : Exposes xs) (i j : Bool) :
    ∃ m, wire xs i j = some m ∧ OpenSourceTable.table xs Trace.openMeet 18 23 i j = some [m] := by
  obtain ⟨w,m,saved,marks,cell⟩ := OpenSourceTable.entry
    (Trace.open_reachable FrontCopyFanHistory.compareRequests) Trace.open_no_earlier Trace.open_active seen i j
  exact ⟨m,by simpa [wire,OpenLocalHistory.wires_eq seen,saved] using marks,cell⟩

theorem table_eq (seen : Exposes xs) : table g pair xs = OpenResidualSource.table g pair xs := by
  funext i j
  cases h : OpenResidualSource.coordinates g pair i j with
  | none => simp [table,OpenResidualSource.table,h]
  | some vb =>
    obtain ⟨v,b⟩ := vb
    obtain ⟨_,l,oldL⟩ := wire_eq seen v.1 v.2
    obtain ⟨_,r,oldR⟩ := wire_eq seen b.1 b.2
    simp [table,OpenResidualSource.table,h,l,r,oldL,oldR]

theorem column_choice (layout : OpenResidualSource.Column g pair col) (seen : Exposes xs) :
    BindingChoice.select (table g pair xs) = some true := by
  rw [table_eq seen]
  exact OpenResidualSource.column_ann layout seen

end S8S10.PortOrigin.OpenResidualWindow
