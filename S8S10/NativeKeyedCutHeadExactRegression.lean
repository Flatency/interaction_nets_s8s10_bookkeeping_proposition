import S8S10.NativeKeyedCutHeadExact
import S8S10.NativeKeyedOldSyntaxCopyRegression

namespace S8S10.PortOrigin.NativeKeyedCutHeadExact.Regression
open NativeKeyedCopiedOperand.Regression
open NativeKeyedBodyStackHistoryRegression (operand_read all_body_compatible)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)

private theorem copy : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := by
  unfold ActiveAt Net.HasWire; decide +kernel

private theorem use : r1.net.HasWire (.port 8 1) (.port 7 1) := by
  unfold Net.HasWire; decide +kernel

private theorem body (b : Bool) :
    rawRead r2.net (labelKey r2) 3 (9::[12+b.toNat,1]) (branch b) (.port 9 2) =
      some (.app (.var 0) (.var 0)) := by cases b <;> decide +kernel

/-- The actual complete selected body support follows from the old syntax
certificate transported into the exact lexical environment and the
argument's head at actual leaves. The latter is derived from the
history-isolation theorem, not from a pre-proved Core. -/
theorem actual_from_heads (b : Bool) (bodyFuel operandRemain : Nat) (enough : 3 ≤ bodyFuel) :
    NativeKeyedUseSurvival.Core r2.net (labelKey r2) 9 8 [12+b.toNat,1]
      (operandRemain+2) (branch b) bodyFuel [] (branch b) (.port 9 2) := by
  have tree := NativeKeyedOldSyntaxCopy.Regression.actual_lexical_certificate b
  have exact := core_iff_cut_heads (key := labelKey r2) wf1 copy selected_live use rfl
    tree.2 (NativeReadCorridorTransfer.mono (body b) enough) (operand_read b operandRemain)
  apply exact.mpr
  intro _ _ _ path _
  exact (NativeKeyedTopOperand.compatible_iff_head (key := labelKey r2) (fuel := operandRemain+1)
    wf1 copy use rfl).mp (all_body_compatible b operandRemain path)

end S8S10.PortOrigin.NativeKeyedCutHeadExact.Regression
