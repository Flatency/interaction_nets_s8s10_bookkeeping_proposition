import S8S10.NativeKeyedCopiedOperandSafe
import S8S10.NativeKeyedTopOperandRegression

namespace S8S10.PortOrigin.NativeKeyedCopiedOperandSafe.Regression

open NativeKeyedCopiedOperand.Regression
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
open NativeKeyedBetaLeaf (ReadSafe RenameSafe)

private abbrev cut (b c : Bool) :=
  FanContext.push (labelKey r2 11 .dupNeg) c (branch b)

/-- Both actual nonempty branches supply the complete selected-operand
part of the older beta Core. All required wire safety is inferred, not
copied from the prior computed old Residual. The actual body routes
insert no additional lexical frame (they consist of APP then fan). -/
theorem actual_packet (b c : Bool) :
    NativeKeyedBetaBody.Compatible (rawMove r2.net (labelKey r2)) 2 (branch b) (cut b c) (.port 8 1) ∧
    ReadSafe r2.net (labelKey r2) 9 8 2 (cut b c) (.port 8 1) ∧
    RenameSafe (rawMove r2.net (labelKey r2)) 2 id [12+b.toNat,1] [12+b.toNat,1]
      (cut b c) (.port 8 1) := by
  have copy : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := by
    unfold ActiveAt Net.HasWire
    decide +kernel
  have use : r1.net.HasWire (.port 8 1) (.port 7 1) := by unfold Net.HasWire; decide +kernel
  have compatible := NativeKeyedTopOperand.Regression.actual_compatible b c 2
  have head :=
    (NativeKeyedTopOperand.compatible_iff_head (key := labelKey r2) (fuel := 1)
      wf1 copy use (by rfl)).mp compatible
  have fresh : 9 ∉ [12+b.toNat,1] := by cases b <;> decide
  simpa only [List.length_nil,Nat.zero_add,List.nil_append] using operand_support (key := labelKey r2) (locals := []) wf1 copy selected_live use rfl
    fresh (operand_at_actual_stack b) head (by simp)

end S8S10.PortOrigin.NativeKeyedCopiedOperandSafe.Regression
