import S8S10.NativeKeyedSyntaxCut
import S8S10.NativeKeyedBodyStackHistoryRegression

namespace S8S10.PortOrigin.NativeKeyedSyntaxCut.Regression
open NativeKeyedCopiedOperand.Regression
open NativeKeyedBodyStackHistoryRegression (beta_prefix beta_only)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)

theorem actual_syntax (b : Bool) :
    Compiler.SyntaxAt r2.net (9::[12+b.toNat,1]) (.port 9 2) (.app (.var 0) (.var 0)) := by
  have lexical : (9::[12+b.toNat,1]).Nodup := by cases b <;> decide
  refine .app (id := 10) (by decide +kernel) (by unfold Net.HasWire; decide +kernel) ?_ ?_
  · exact .var lexical rfl (by decide +kernel)
      (.via (id := 11) (by unfold Net.HasWire; decide +kernel) (.inl rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))
  · exact .var lexical rfl (by decide +kernel)
      (.via (id := 11) (by unfold Net.HasWire; decide +kernel) (.inr rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))

private theorem body_here (b : Bool) :
    rawRead r2.net (labelKey r2) 3 (9::[12+b.toNat,1]) (branch b) (.port 9 2) =
      some (.app (.var 0) (.var 0)) := by cases b <;> decide +kernel

/-- Both actual branch callers instantiate the general compiled theorem.
There is no case-by-case binder traversal in the Core proof. -/
theorem actual_core (b : Bool) (bodyBudget : 3 ≤ n) (operandBudget : 2 ≤ k) :
    NativeKeyedUseSurvival.Core r2.net (labelKey r2) 9 8 [12+b.toNat,1]
      k (branch b) n [] (branch b) (.port 9 2) :=
  compiled_core (appId := 8) closed beta_prefix beta_only fire1 ⟨rfl,rfl⟩ actual_keys.1
    (by decide +kernel) (by unfold Net.HasWire; decide +kernel) (by unfold Net.HasWire; decide +kernel)
    (by decide) selected_live (actual_syntax b)
    (NativeReadCorridorTransfer.mono (body_here b) bodyBudget)
    (NativeReadCorridorTransfer.mono (operand_at_actual_stack b) operandBudget)

/-- The old full residual uses the two structural Core proofs. -/
theorem actual_residual :
    NativeKeyedUseFrontier.Residual r2.net (labelKey r2) 9 8 30 [] (fun _ => []) (.pin 0) := by
  change (True ∧ NativeKeyedUseSurvival.Core r2.net (labelKey r2) 9 8 [12,1] 23 (branch false)
            22 [] (branch false) (.port 9 2)) ∧
    NativeKeyedUseSurvival.Core r2.net (labelKey r2) 9 8 [13,1] 24 (branch true) 23
      [] (branch true) (.port 9 2)
  exact ⟨⟨trivial,actual_core false (by decide) (by decide)⟩,
    actual_core true (by decide) (by decide)⟩

theorem actual_two : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedUseFrontier.root_develop wf2 fire2 rfl nonidentity old_root actual_residual
  rw [show f2.negativeId = 8 from rfl,logical_count] at result
  exact result

end S8S10.PortOrigin.NativeKeyedSyntaxCut.Regression
