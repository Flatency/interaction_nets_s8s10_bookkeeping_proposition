import S8S10.NativeKeyedUseFrontier
import S8S10.NativeKeyedBetaFrontierRegression

/-! Existing compiled histories only. All input checks concern old reads,
nonidentity, residual Core and counts; no new-net read is computed. -/
namespace S8S10.PortOrigin.NativeKeyedUseFrontier.Regression
open NativeBalancedFanRead (rawRead)
open NativeBetaReadableDevelopment.Witness
open NativeKeyedBetaFrontier.Regression (empty frontier_count copied_count)

private theorem old (b) : rawRead (once b).net (NativeRetainedFanNames.labelKey (once b))
    30 [] empty (.pin 0) = some (middle b) := by cases b <;> decide +kernel

private theorem residual (b) : Residual (once b).net (NativeRetainedFanNames.labelKey (once b))
    (second b).positiveId (second b).negativeId 30 [] empty (.pin 0) := by cases b <;> decide +kernel

attribute [local irreducible] Residual

/-- The same second physical firing develops zero or two logical occurrences. -/
theorem second_develops (b) :
    ∃ u k, Schedule.Steps Term.Beta (copies b) (middle b) u ∧
      rawRead (twice b).net (NativeRetainedFanNames.labelKey (twice b)) k [] empty (.pin 0) = some u := by
  have result := root_develop
    (r := once b) (s := twice b) (f := second b) (o := oracle)
    (fuel := 30) (ctx := empty) (t := middle b)
    ((first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b)))
    (second_fire b) rfl (second_nondirect b) (old b) (residual b)
  rw [frontier_count] at result
  exact result

attribute [local semireducible] Residual

private theorem copied_residual : Residual NativeAnnLastWitness.s2.net
    (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s2) 12 8 40 [] empty (.pin 0) := by
  decide +kernel

private theorem copied_nondirect :
    ¬ NativeAnnLastWitness.s2.net.HasWire (.port 12 1) (.port 12 2) := by
  unfold Net.HasWire
  decide +kernel

/-- The actual ANN-last copied checkpoint is keyed-readable, while its
ordinary root fails for all fuel. Use survival is inferred through its fans. -/
theorem copied_develops : ∃ u k,
    Schedule.Steps Term.Beta 1 NativeAnnLastWitness.afterFirstSource u ∧
    rawRead NativeAnnLastWitness.s3.net (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s3)
      k [] empty (.pin 0) = some u := by
  have wf := NativeAnnLastWitness.fire1.wellFormed
    (NativeAnnLastWitness.fire0.wellFormed
      (compileRoot_wellFormed _ _ NativeAnnLastWitness.closed))
  have result := root_develop wf NativeAnnLastWitness.fire2 rfl copied_nondirect
    (NativeAnnLastRetained.checkpoints .copy) copied_residual
  simpa only [NativeAnnLastWitness.f2,frameOf,copied_count] using result

end S8S10.PortOrigin.NativeKeyedUseFrontier.Regression
