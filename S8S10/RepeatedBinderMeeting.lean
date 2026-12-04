import S8S10.RepeatedBinderHistory
import S8S10.RepeatedBinderPorts
import S8S10.BindingChoice

namespace S8S10.PortOrigin.RepeatedBinderMeeting
open RepeatedBinderHistory (Wire Exposes)

/-- The positive front selects a copy of the binder, the original negative
    fork selects a use of x. Obtain both requests from the candidate ports
    before probing the source fragment retained by a legal β history. -/
def probe (moves : List Source.Addr) (r : RefState) (p n : Nat) (i j : Bool) :
    Option (List RepeatedBinderHistory.Wire) := do
  let pos ← RepeatedBinderPorts.positive r p i
  let neg ← RepeatedBinderPorts.negative r n j
  RepeatedBinderHistory.wires moves pos neg

theorem physical_wires (pair : RepeatedBinderPorts.matches r p n = true)
    (seen : Exposes moves) (i j : Bool) :
    probe moves r p n i j = some [RepeatedBinderHistory.expected i j] := by
  unfold probe
  rw [(RepeatedBinderPorts.marks pair i).1, (RepeatedBinderPorts.marks pair j).2]
  exact RepeatedBinderHistory.source_wires seen i j

theorem requires_comm (pair : RepeatedBinderPorts.matches r p n = true)
    (seen : Exposes moves) (choice : Bool) :
    PreservesBinding (BindingChoice.binding (probe moves r p n)) choice ↔ choice = false := by
  have allCells (i j : Bool) : BindingChoice.binding (probe moves r p n) i j := by
    simp [BindingChoice.binding, physical_wires pair seen]
  cases choice with
  | false => simp [PreservesBinding, Patch.supports_comm, allCells]
  | true =>
    constructor
    · intro h
      have bad := (h false true).mpr (allCells false true)
      contradiction
    · intro h; contradiction

end S8S10.PortOrigin.RepeatedBinderMeeting
