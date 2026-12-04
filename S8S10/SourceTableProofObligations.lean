import S8S10.SourceTableSearch

namespace S8S10.PortOrigin.SourceTableProofObligations

open Schedule (Trace Steps)
open SourceTableSemantics (Reader Compatible Fires)
open SourceTableReference (Covered Coherent answer paired)
open SourceTableSearch (Search)
open SourceTableDriverCriterion (DriverSound BoundsCopies SoundAt)
open FrontCopyFanHistory (compareRequests)
open SourceTableCopyHorizon (stage)

/-- Only the actual stopped driver's frame count is charged. Its fuel may
    exceed that count, and the function F may be nonmonotone. -/
def DriverCost (F : Cost.Bound) : Prop := ∀ {A t k r}, t.Closed →
    ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
    r.past.length ≤ F (compileRoot A t).nodes.length r.past.length

private theorem length_at (p : Steps (RefStep o) k (refInit A t) r) : r.past.length = k := by
  obtain ⟨fs,tr,len⟩ := p.labels
  simpa [FixedReference.past_of_trace tr,refInit] using len

theorem driver_cost_iff (ok : Compatible R) (covered : SourceTableProblem.Coverage R) :
    DriverCost F ↔ ∀ {A t fs r}, t.Closed → Trace (Fires R t) fs (refInit A t) r →
      ReferenceCertificate.stopped r.net = true → fs.length ≤ F (compileRoot A t).nodes.length fs.length := by
  constructor
  · intro cost A t fs r ct strict stopped
    have native := (SourceTableNativeCoverage.native_iff ok ct (covered ct A)).mp strict
    let sim := FrontCopyFanRefinement.refinement
    obtain ⟨v,done_,run,_⟩ := sim.drive_of_halt FrontCopyMachine.commit_visible (sim.initial A t ct)
      native.steps ((ReferenceCertificate.stopped_iff ..).mp stopped)
    exact length_at run ▸ cost ct done_
  · intro bound A t k r ct done_
    obtain ⟨⟨_,_,run⟩,halt⟩ := ReferenceDriver.sound done_
    obtain ⟨fs,path,len⟩ := run.labels
    have strict := (SourceTableNativeCoverage.native_iff ok ct (covered ct A)).mpr path
    simpa only [length_at run,← len] using bound ct strict ((ReferenceCertificate.stopped_iff ..).mpr halt)

/-- Exact joint criterion for a table reader with an executable bounded
    search. Coverage is part of the claim, including on divergent programs.
    The local candidate and its retained-root observer are fixed here. -/
theorem meets_and_coverage_iff (s : Search R) (ok : Compatible R) (coherent : Coherent R)
    (fallback : Oracle) (F : Cost.Bound) :
    (SourceTableProblem.Coverage R ∧ MeetsSpec (paired R) (SourcePrefixReplay.completeWith (answer R) fallback)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical F AmbientCopySpec.reference) ↔
    (∀ {t}, t.Closed → ∀ A h, ∃ m, s.checkpoint A t h m = true) ∧
    (∀ {t}, t.Closed → ∀ A, DriverSound A t) ∧
    (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) → ∃ b, ∀ h,
      AffinePotential.copies ((stage allLAPP t h).frames.map Frame.action) ≤ b) ∧ DriverCost F := by
  have tests : SourceTableProblem.Coverage R ↔ ∀ {t}, t.Closed → ∀ A h, ∃ m, s.checkpoint A t h m = true :=
    ⟨fun cov _ ct A => (s.coverage_iff ok ct A).mp (cov ct A),
      fun checks _ ct A => (s.coverage_iff ok ct A).mpr (checks ct A)⟩
  constructor
  · rintro ⟨cov,meets⟩
    obtain ⟨sound,frozen,paid⟩ := (SourceTableProblem.front_meets_iff ok coherent cov AmbientCopySpec.agreement).mp meets
    refine ⟨tests.mp cov,(SourceTableDriverCriterion.public_sound_iff ok cov).mp sound,?_,(driver_cost_iff ok cov).mpr paid⟩
    intro t ct nf
    obtain ⟨b,bnd⟩ := (SourceTableDriverCriterion.public_frozen_iff ok (fun ct => cov ct allLAPP)
      (fun {_} ct {_ _} pre stop => sound ct pre stop)).mp frozen ct nf
    exact ⟨b,(SourceTableCopyHorizon.bounds_iff ok ct (cov ct allLAPP) b).mp bnd⟩
  · rintro ⟨checkpoints,drivers,copies,cost⟩
    have cov : SourceTableProblem.Coverage R := tests.mpr checkpoints
    have sound : SourceTableProblem.Sound R AmbientCopySpec.reference :=
      (SourceTableDriverCriterion.public_sound_iff ok cov).mpr drivers
    refine ⟨cov,(SourceTableProblem.front_meets_iff ok coherent cov AmbientCopySpec.agreement).mpr
      ⟨sound,?_,(driver_cost_iff ok cov).mp cost⟩⟩
    apply (SourceTableDriverCriterion.public_frozen_iff ok (fun ct => cov ct allLAPP)
      (fun {_} ct {_ _} pre stop => sound ct pre stop)).mpr
    intro t ct nf
    obtain ⟨b,le⟩ := copies ct nf
    exact ⟨b,(SourceTableCopyHorizon.bounds_iff ok ct (cov ct allLAPP) b).mpr le⟩

theorem unit_cost : DriverCost (fun _ u => u) := fun _ _ => Nat.le_refl _

end S8S10.PortOrigin.SourceTableProofObligations
