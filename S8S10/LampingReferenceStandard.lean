import S8S10.CopiedReaderAgreement
import S8S10.CopiedWireProjection
import S8S10.NeededResultSpec

namespace S8S10.PortOrigin.LampingReferenceStandard

open SourceReportSchedules (reader completion)
open ReachableSourceReference (Represents closedInputs)
open CopiedReturnReference (reports)
open LampingProjection (encode)
open TerminalReportTables (Decisions)
open SourceTableReference (paired)

/-- Obligations for the reference semantics alone. Native scheduling and
    APP/LAPP placement remain universal in soundness. The upstream evaluator
    fixes the expected root value and never schedules an S8S10 interaction. -/
structure Standard (obs : ReferenceObservation) : Prop where
  sites : CopiedReaderAgreement.Sites
  sound : ∀ {A t fs z} (ct : t.Closed), Decisions reports A t fs z →
    ∃ (h : Lamping.Lambda.HasNF (encode t)) (v : Term),
      obs.denotes z v ∧ NeededResultSpec.result ct h = encode v
  frozen : ∀ {t : Term}, t.Closed → Lamping.Lambda.HasNF (encode t) →
    ∃ fs z, Decisions reports allLAPP t fs z

private theorem report_sites : CopiedReaderAgreement.Sites ↔
    SourceDecisionView.Covered (reader reports) closedInputs ∧ NamedFanAgreement.Reconciles reports closedInputs :=
  CopiedReaderAgreement.sites_iff.symm.trans (CopiedReturnDecisions.sites_iff.symm.trans CopiedReturnReference.sites_iff)

theorem standard_iff : Standard obs ↔ NeededResultSpec.Reference reports obs := by
  constructor
  · intro h
    exact ⟨(report_sites.mp h.sites).1,(report_sites.mp h.sites).2,h.sound,h.frozen⟩
  · intro h
    exact ⟨report_sites.mpr ⟨h.coverage,h.agreement⟩,h.sound,h.frozen⟩

/-- A semantic standard can be established (or refuted) without producing
    any local machine and without proposing a resource bound. -/
theorem reference_iff (obs : ReferenceObservation) :
    (∃ o, Represents (reader reports) closedInputs o ∧ ReferenceAdequate (paired (reader reports)) o obs) ↔
      Standard obs := by
  rw [standard_iff,← NeededResultSpec.reference_iff,← CertifiedBookkeepingSpec.reference_iff,
    ← ReportReferenceCriteria.reference_iff]
  constructor
  · rintro ⟨o,rep,ok⟩
    obtain ⟨cov,agreement⟩ := ReportReferenceCriteria.exists_policy_iff.mp ⟨o,rep⟩
    have canon : Represents (reader reports) closedInputs (completion reports) :=
      ReportReferenceCriteria.exact_policy cov agreement
    exact ⟨canon,(canon.observer_iff obs).mpr ((rep.observer_iff obs).mp ok)⟩
  · exact fun h => ⟨_,h⟩

/-- Testing a proposed implementation adds exactly the public structural
    refinement and metered work obligations to the same reference standard. -/
theorem implementation_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader reports) closedInputs o ∧ MeetsSpec (paired (reader reports)) o B I phys F obs) ↔
      Standard obs ∧ PhysicalAddressReadback.Structural (completion reports) B I ∧
        CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [NeededResultSpec.specification_iff,standard_iff]

end S8S10.PortOrigin.LampingReferenceStandard
