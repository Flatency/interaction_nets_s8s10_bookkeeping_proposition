import S8S10.ReferenceSource

namespace S8S10.PortOrigin.LampingReferenceTraces

open Schedule (Trace)

/-- A legal structural interaction allowing either fan patch. Each event
    is counted; only the list of fan commitments is used as a condition. -/
def AnyFire (r : RefState) (f : Frame) (s : RefState) : Prop := ∃ o, RefFire o r f s

theorem forget (path : Trace (RefFire o) fs r s) : Trace AnyFire fs r s := by
  induction path with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨_,h⟩ ih

end S8S10.PortOrigin.LampingReferenceTraces
