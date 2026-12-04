import S8S10.NativeKeyedFrontierInference
import S8S10.NativeKeyedBetaFrontierRegression

/-! Reuse the previous real histories, checking only residual body support.
No exterior-retention or new-read computation enters these proofs. -/
namespace S8S10.PortOrigin.NativeKeyedFrontierInference.Regression
open NativeBalancedFanRead (rawRead)
open NativeBetaReadableDevelopment.Witness
open NativeKeyedBetaFrontier.Regression (empty frontier_count copied_count)

private theorem old (b) : rawRead (once b).net (NativeRetainedFanNames.labelKey (once b))
    30 [] empty (.pin 0) = some (middle b) := by cases b <;> decide +kernel

/-- The connected but absent second redex needs no selected-body certificate. -/
theorem zero_read : ∃ k, rawRead (twice false).net (NativeRetainedFanNames.labelKey (twice false))
    k [] empty (.pin 0) = some (middle false) :=
  zero_preserves ((first_fire false).wellFormed (compileRoot_wellFormed _ _ (closed false)))
    (second_fire false) rfl (old false) (frontier_count false)

private theorem two_bodies : Bodies (once true).net (NativeRetainedFanNames.labelKey (once true))
    (second true).positiveId (second true).negativeId 30 [] empty (.pin 0) := by decide +kernel

attribute [local irreducible] Bodies

theorem two_read : ∃ u k, Schedule.Steps Term.Beta 2 (middle true) u ∧
    rawRead (twice true).net (NativeRetainedFanNames.labelKey (twice true)) k [] empty (.pin 0) = some u := by
  have result := root_develop
    ((first_fire true).wellFormed (compileRoot_wellFormed _ _ (closed true)))
    (second_fire true) rfl (old true) two_bodies
  rw [frontier_count] at result
  exact result

attribute [local semireducible] Bodies

private theorem copied_bodies : Bodies NativeAnnLastWitness.s2.net
    (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s2) 12 8 40 [] empty (.pin 0) := by
  decide +kernel

/-- Directly apply the inferred exterior through the old ordinary-unreadable
interval, with the original dynamic producer keys and ANN-last schedule. -/
theorem copied_develops : ∃ u k,
    Schedule.Steps Term.Beta 1 NativeAnnLastWitness.afterFirstSource u ∧
    rawRead NativeAnnLastWitness.s3.net (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s3)
      k [] empty (.pin 0) = some u := by
  have wf := NativeAnnLastWitness.fire1.wellFormed
    (NativeAnnLastWitness.fire0.wellFormed
      (compileRoot_wellFormed _ _ NativeAnnLastWitness.closed))
  have result := root_develop wf NativeAnnLastWitness.fire2 rfl
    (NativeAnnLastRetained.checkpoints .copy) copied_bodies
  simpa only [NativeAnnLastWitness.f2,frameOf,copied_count] using result

/-- This application does not rely on an ordinary successful root. -/
theorem copied_ordinary_unreadable (fuel : Nat) :
    DemandTransparentRead.readAt NativeAnnLastWitness.s2.net fuel [] (.pin 0) = none :=
  NativeAnnLastWitness.unreadable_root .copied fuel []

end S8S10.PortOrigin.NativeKeyedFrontierInference.Regression
