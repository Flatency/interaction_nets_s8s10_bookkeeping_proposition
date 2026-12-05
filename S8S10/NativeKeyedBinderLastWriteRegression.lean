import S8S10.NativeKeyedBinderLastWrite
import S8S10.NativeKeyedCopiedOperandRegression

namespace S8S10.PortOrigin.NativeKeyedBinderLastWrite.Regression
open NativeKeyedCopiedOperand.Regression
open NativeRetainedFanNames (labelKey)

private abbrev key := labelKey r2
private abbrev leaf (b : Bool) := Endpoint.port 10 (if b then 1 else 0)

/-- On each actual use corridor, the negative node does write its own
key, but not the distinct enclosing producer that the operand inspects. -/
theorem real_use_writes_own (b : Bool) :
    Corridor r2.net key (key 11 .dupNeg) 9 (leaf b) (some b) := by
  cases b
  · refine .via (n := 11) (b := false) (later := none) ?_ ?_ ?_
    · unfold Net.HasWire; decide +kernel
    · decide +kernel
    · exact .direct (by unfold Net.HasWire; decide +kernel)
  · refine .via (n := 11) (b := true) (later := none) ?_ ?_ ?_
    · unfold Net.HasWire; decide +kernel
    · decide +kernel
    · exact .direct (by unfold Net.HasWire; decide +kernel)

theorem real_use_spares_operand (b : Bool) :
    Corridor r2.net key (some originKey) 9 (leaf b) none := by
  cases b
  · refine .via (n := 11) (b := false) (later := none) ?_ ?_ ?_
    · unfold Net.HasWire; decide +kernel
    · decide +kernel
    · exact .direct (by unfold Net.HasWire; decide +kernel)
  · refine .via (n := 11) (b := true) (later := none) ?_ ?_ ?_
    · unfold Net.HasWire; decide +kernel
    · decide +kernel
    · exact .direct (by unfold Net.HasWire; decide +kernel)

end S8S10.PortOrigin.NativeKeyedBinderLastWrite.Regression
