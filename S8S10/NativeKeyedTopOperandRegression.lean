import S8S10.NativeKeyedTopOperand
import S8S10.NativeKeyedCopiedOperandRegression

namespace S8S10.PortOrigin.NativeKeyedTopOperand.Regression

open NativeKeyedCopiedOperand.Regression
open NativeKeyedStackEffects (PathEdits)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)

private abbrev inspected := labelKey r2 14 .dupPos
private abbrev atCut (b c : Bool) :=
  FanContext.push (labelKey r2 11 .dupNeg) c (branch b)

/-- Both actual body branches make no edit at the operand's inspected
producer, even though each branch pushes its own different key. -/
theorem path_at_inspected (b c : Bool) :
    PathEdits r2.net (labelKey r2) inspected (branch b) (.port 9 2)
      (atCut b c) (.port 11 0) [] := by
  cases c
  · exact .next rfl .fn (.next rfl .follow .here)
  · exact .next rfl .arg (.next rfl .follow .here)

/-- The new finite-path lemma discharges the actual nonempty operand
compatibility at every fuel. The geometric hypothesis is the old
physical binder-use wire of the actual outer lambda copy. -/
theorem actual_compatible (b c : Bool) (fuel : Nat) :
    NativeKeyedBetaBody.Compatible (rawMove r2.net (labelKey r2)) fuel (branch b)
      (atCut b c) (.port 8 1) := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
    have live : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := by
      unfold ActiveAt Net.HasWire
      decide +kernel
    have use : r1.net.HasWire (.port 8 1) (.port 7 1) := by unfold Net.HasWire; decide +kernel
    exact compatible_of_path (key := labelKey r2) (fuel := fuel) wf1 live use rfl
      (path_at_inspected b c) (summary := ⟨[],[]⟩) rfl rfl

end S8S10.PortOrigin.NativeKeyedTopOperand.Regression
