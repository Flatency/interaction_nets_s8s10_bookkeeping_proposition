import S8S10.NativeKeyedBetaFrontier
import S8S10.NativeBetaMultiplicityWitness
import S8S10.NativeAnnLastRetained

/-! Reuse existing compiled histories, with real retained producer keys.
Only old reads, frontier support and old counts are checked by computation;
the post-reading and its term are supplied by the general frontier theorem. -/
namespace S8S10.PortOrigin.NativeKeyedBetaFrontier.Regression
open NativeBalancedFanRead (rawRead)
open NativeBetaReadableDevelopment.Witness

def empty : FanContext.Context (Option LampingReadbackConstruction.ForkKey) := fun _ => []

private theorem old (b) : rawRead (once b).net (NativeRetainedFanNames.labelKey (once b))
    30 [] empty (.pin 0) = some (middle b) := by cases b <;> decide +kernel

private theorem supported (b) : SupportedFrontier (once b).net (NativeRetainedFanNames.labelKey (once b))
    (second b).positiveId (second b).negativeId 30 [] empty (.pin 0) := by cases b <;> decide +kernel

theorem frontier_count (b) : count (once b).net (NativeRetainedFanNames.labelKey (once b))
    (second b).negativeId 30 empty (.pin 0) = copies b := by cases b <;> decide +kernel

attribute [local irreducible] SupportedFrontier

/-- The single second physical beta yields an inferred source reduct with
exactly 0 or 2 logical steps. No target post-read is an input. -/
theorem second_develops (b) :
    ∃ u k, Schedule.Steps Term.Beta (copies b) (middle b) u ∧
      rawRead (twice b).net (NativeRetainedFanNames.labelKey (twice b)) k [] empty (.pin 0) = some u := by
  have result := NativeKeyedBetaFrontier.root_develop
    (r := once b) (s := twice b) (f := second b) (o := oracle)
    (fuel := 30) (ctx := empty) (t := middle b)
    ((first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b)))
    (second_fire b) rfl (old b) (supported b)
  rw [frontier_count] at result
  exact result

attribute [local semireducible] SupportedFrontier

/-- The zero-frontier case preserves the old term, by the nil source path. -/
theorem zero_read : ∃ k, rawRead (twice false).net (NativeRetainedFanNames.labelKey (twice false))
    k [] empty (.pin 0) = some (middle false) := by
  obtain ⟨u,k,steps,read⟩ := second_develops false
  change Schedule.Steps Term.Beta 0 (middle false) u at steps
  cases steps
  exact ⟨k,read⟩

theorem two_read : ∃ u k, Schedule.Steps Term.Beta 2 (middle true) u ∧
    rawRead (twice true).net (NativeRetainedFanNames.labelKey (twice true)) k [] empty (.pin 0) = some u :=
  second_develops true

/-- Both tests are actual prefixes from closed, all-APP compiled sources. -/
theorem reachable (b) :
    Schedule.Trace (RefFire oracle) [first b,second b] (initial b) (twice b) := run b

/-- Also reuse the existing LAM-copy checkpoint: its ordinary root is
unreadable, but its finite actual keyed frontier satisfies the same theorem.
The original ANN-last schedule is left untouched; no early ANN is invoked. -/
private theorem copied_support : SupportedFrontier NativeAnnLastWitness.s2.net
    (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s2) 12 8 40 [] empty (.pin 0) := by
  decide +kernel

theorem copied_count : count NativeAnnLastWitness.s2.net
    (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s2) 8 40 empty (.pin 0) = 1 := by
  decide +kernel

theorem copied_develops : ∃ u k,
    Schedule.Steps Term.Beta 1 NativeAnnLastWitness.afterFirstSource u ∧
    rawRead NativeAnnLastWitness.s3.net (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s3)
      k [] empty (.pin 0) = some u := by
  have wf := NativeAnnLastWitness.fire1.wellFormed
    (NativeAnnLastWitness.fire0.wellFormed
      (compileRoot_wellFormed _ _ NativeAnnLastWitness.closed))
  have result := root_develop wf NativeAnnLastWitness.fire2 rfl
    (NativeAnnLastRetained.checkpoints .copy) copied_support
  simpa only [NativeAnnLastWitness.f2,frameOf,copied_count] using result

end S8S10.PortOrigin.NativeKeyedBetaFrontier.Regression
