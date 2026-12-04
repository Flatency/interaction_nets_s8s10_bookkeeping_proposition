import S8S10.SourceTableNativeCoverage
import S8S10.SourceTableProblem
import S8S10.AmbientResultCertificate

namespace S8S10.PortOrigin.SourceTableDriverCriterion

open Schedule (Trace)
open SourceTableSemantics (Reader Fires Compatible)
open SourceTableReference (Covered)
open FrontCopyFanHistory (compareRequests)
open AmbientResultCertificate (verify)

/-- The terminal correctness condition at a single placement and closed input. -/
def SoundAt (R : Reader) (A : Placement) (t : Term) : Prop := ∀ {fs r},
    Trace (Fires R t) fs (refInit A t) r → ReferenceCertificate.stopped r.net = true →
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ t.NormalFormOf v

/-- The driver checks its own result against a finite source beta script. -/
def DriverSound (A : Placement) (t : Term) : Prop := ∀ {k r},
    ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
    ∃ v depth moves, verify r depth moves = some v

/-- Terminal schedules may have different physical histories. The retained
    observation is invariant at their endpoints, so one driver suffices. -/
theorem sound_iff_driver (ok : Compatible R) (ct : t.Closed) (cover : Covered R A t) :
    SoundAt R A t ↔ DriverSound A t := by
  constructor
  · intro sound k r done_
    obtain ⟨⟨_,_,steps⟩,stop⟩ := ReferenceDriver.sound done_
    obtain ⟨fs,tr,_⟩ := steps.labels
    have strict := (SourceTableNativeCoverage.native_iff ok ct cover).mpr tr
    obtain ⟨v,read,nf⟩ := sound strict ((ReferenceCertificate.stopped_iff ..).mpr stop)
    exact ⟨v,(AmbientResultCertificate.exists_verify_iff ct steps).mpr ⟨stop,read,nf⟩⟩
  · intro certified fs r path stopped
    have tr := (SourceTableNativeCoverage.native_iff ok ct cover).mp path
    have halt := (ReferenceCertificate.stopped_iff compareRequests r).mp stopped
    let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
    obtain ⟨u,done_,steps,reads⟩ := sim.drive_of_halt FrontCopyMachine.commit_visible
      (sim.initial A t ct) tr.steps halt
    obtain ⟨v,depth,moves,hit⟩ := certified done_
    obtain ⟨_,read,nf⟩ := (AmbientResultCertificate.exists_verify_iff ct steps).mp ⟨depth,moves,hit⟩
    exact ⟨v,(reads v).mpr read,nf⟩

theorem public_sound_iff (ok : Compatible R) (allCovered : SourceTableProblem.Coverage R) :
    SourceTableProblem.Sound R AmbientCopySpec.reference ↔ ∀ {t}, t.Closed → ∀ A, DriverSound A t := by
  constructor
  · intro sound t ct A
    exact (sound_iff_driver ok ct (allCovered ct A)).mp (fun pre stop => sound ct pre stop)
  · intro drivers A t fs r ct pre stop
    exact (sound_iff_driver ok ct (allCovered ct A)).mpr (drivers ct A) pre stop

/-- All syntax-copy and COMM events are counted on all finite strict paths,
    including events in disconnected components. -/
def BoundsCopies (R : Reader) (A : Placement) (t : Term) (b : Nat) : Prop :=
  ∀ {fs r}, Trace (Fires R t) fs (refInit A t) r → AffinePotential.copies (fs.map Frame.action) ≤ b

theorem bounded_iff_native (ok : Compatible R) (ct : t.Closed) (cover : Covered R A t) :
    (∃ b, BoundsCopies R A t b) ↔ FrontCopyFanRefinement.BoundedCopies A t := by
  constructor
  · rintro ⟨b,bound⟩
    exact ⟨b,fun path => bound ((SourceTableNativeCoverage.native_iff ok ct cover).mpr path)⟩
  · rintro ⟨b,bound⟩
    exact ⟨b,fun path => bound ((SourceTableNativeCoverage.native_iff ok ct cover).mp path)⟩

/-- Explicit fuel from a uniform source-side prefix bound. No normalization
    or observation hypothesis is needed for the driver to stop. -/
theorem finish_of_copy_bound (ok : Compatible R) (ct : t.Closed) (cover : Covered R A t)
    (bound : BoundsCopies R A t b) :
    ∃ r, ReferenceDriver.finish? compareRequests (6 * (compileRoot A t).nodes.length + 11*b)
      (refInit A t) = some r := by
  apply ReferenceDriver.finish_of_bound
  intro k r pre
  obtain ⟨fs,path,len⟩ := pre.labels
  have cost := AffinePotential.compiled_prefix ct path
  have copies := bound ((SourceTableNativeCoverage.native_iff ok ct cover).mpr path)
  omega

/-- On a specified normalizable frozen input with terminal soundness, a
    uniform copy bound is necessary and sufficient for conservative completeness. -/
theorem frozen_iff_copy_bound (ok : Compatible R) (ct : t.Closed) (cover : Covered R allLAPP t)
    (sound : SoundAt R allLAPP t) (nf : t.NormalFormOf v) :
    (∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧
      ReferenceCertificate.stopped r.net = true ∧ AmbientCopySpec.reference.denotes r v) ↔
      ∃ b, BoundsCopies R allLAPP t b := by
  constructor
  · rintro ⟨_,r,path,stopped,_⟩
    have tr := (SourceTableNativeCoverage.native_iff ok ct cover).mp path
    let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
    obtain ⟨_,done_,_⟩ := sim.drive_of_halt FrontCopyMachine.commit_visible (sim.initial allLAPP t ct)
      tr.steps ((ReferenceCertificate.stopped_iff compareRequests r).mp stopped)
    exact (bounded_iff_native ok ct cover).mpr
      ((FrontCopyFanRefinement.halt_iff_bounded_copies ct allLAPP).mp ⟨_,_,done_⟩)
  · rintro ⟨b,bound⟩
    obtain ⟨r,done_⟩ := finish_of_copy_bound ok ct cover bound
    obtain ⟨⟨_,_,steps⟩,stop⟩ := ReferenceDriver.sound done_
    obtain ⟨fs,path,_⟩ := steps.labels
    have strict := (SourceTableNativeCoverage.native_iff ok ct cover).mpr path
    have stopped := (ReferenceCertificate.stopped_iff ..).mpr stop
    obtain ⟨w,read,real⟩ := sound strict stopped
    exact ⟨fs,r,strict,stopped,real.unique nf ▸ read⟩

theorem public_frozen_iff (ok : Compatible R) (cov : ∀ {t}, t.Closed → Covered R allLAPP t)
    (sound : ∀ {t}, t.Closed → SoundAt R allLAPP t) :
    SourceTableProblem.FrozenComplete R AmbientCopySpec.reference ↔
      ∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) → ∃ b, BoundsCopies R allLAPP t b := by
  constructor
  · rintro frozen t ct ⟨v,nf⟩
    exact (frozen_iff_copy_bound ok ct (cov ct) (sound ct) nf).mp (frozen ct nf)
  · intro bounded t v ct nf
    exact (frozen_iff_copy_bound ok ct (cov ct) (sound ct) nf).mpr (bounded ct ⟨v,nf⟩)

end S8S10.PortOrigin.SourceTableDriverCriterion
