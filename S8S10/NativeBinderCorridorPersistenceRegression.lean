import S8S10.NativeBinderCorridorPersistence
import S8S10.NativeKeyedCopiedOperandRegression

namespace S8S10.PortOrigin.NativeBinderCorridorPersistence.Regression
open NativeKeyedCopiedOperand.Regression
open NativeRetainedFanNames (labelKey)
open NativeKeyedBinderLastWrite (Corridor)

/-- The same actual variable-use path and key write survive both the
outer beta and first lambda copy. The mixed trace theorem requires
only boundary survival, not a check of the intervening fan. -/
theorem actual_retained :
    Corridor r2.net (labelKey r2) (labelKey r0 11 .dupNeg) 9 (.port 10 0) (some false) := by
  have old : Corridor r0.net (labelKey r0) (labelKey r0 11 .dupNeg) 9 (.port 10 0) (some false) := by
    refine .via (n := 11) (b := false) (later := none) ?_ ?_ ?_
    · unfold Net.HasWire; decide +kernel
    · decide +kernel
    · exact .direct (by unfold Net.HasWire; decide +kernel)
  apply preserves_trace (compileRoot_wellFormed (fun _ => true) source closed) pretrace old
  intro f member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl <;> decide

end S8S10.PortOrigin.NativeBinderCorridorPersistence.Regression
