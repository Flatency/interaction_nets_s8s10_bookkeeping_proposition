import S8S10.CompleteKeyReferenceCore
import S8S10.CompleteMeetingKeys
import S8S10.FiniteNativeReplay
import S8S10.ReachablePortAgreement

namespace S8S10.PortOrigin.CompleteKeyReference

open CompleteMeetingKeys (Key key oldKey)
open SourcePlacementRecovery (fromGraph placement)
open SourceTableSemantics (Reader Fires Justifies)
open ReachableSourceReference (closedInputs Represents)
open SourceDecisionView (Site)
open SourceTableReference (paired)
open Schedule (Trace)

/-- There is a complete name even on a prefix admitted by a partial or
    inconsistent reader. No proposed reference answer or totality of D is needed. -/
theorem names (c : Site R closedInputs) : ∃ k, key c.term c.state c.positive c.negative = some k := by
  obtain ⟨_,run⟩ := FiniteNativeReplay.fixed c.path
  exact CompleteMeetingKeys.total c.allowed run.steps c.live

theorem compatible (D : SourceReportSchedules.Reports) :
    ReachablePortAgreement.Same (SourceReportSchedules.reader D) (reader (lift D)) closedInputs := by
  intro c d
  obtain ⟨k,id⟩ := names c
  exact exists_congr fun _ => exists_congr fun _ => and_congr_left fun _ => (report_iff id).symm

/-- Exactly the same complete records of native steps are accepted; in
    particular the new total names cannot silently fill a missing report. -/
theorem traces (D : SourceReportSchedules.Reports) (ct : t.Closed) :
    Trace (Fires (reader (lift D)) t) fs (refInit A t) r ↔ Trace (Fires (SourceReportSchedules.reader D) t) fs (refInit A t) r :=
  SourceAllowedRuns.AgreesFrom.traces (ReachablePortAgreement.agrees (compatible D) (show closedInputs A t from ct)) .nil

theorem reference (D : SourceReportSchedules.Reports) (o : Oracle) (obs : ReferenceObservation) :
    (Represents (SourceReportSchedules.reader D) closedInputs o ∧ ReferenceAdequate (paired (SourceReportSchedules.reader D)) o obs) ↔
      (Represents (reader (lift D)) closedInputs o ∧ ReferenceAdequate (paired (reader (lift D))) o obs) :=
  ReachablePortAgreement.reference (compatible D)

theorem implementation (D : SourceReportSchedules.Reports) {B : Implementation L M} {I : Interpretation L M} {phys : Observer L M} :
    (Represents (SourceReportSchedules.reader D) closedInputs o ∧ MeetsSpec (paired (SourceReportSchedules.reader D)) o B I phys F obs) ↔
      (Represents (reader (lift D)) closedInputs o ∧ MeetsSpec (paired (reader (lift D))) o B I phys F obs) :=
  ReachablePortAgreement.implementation (compatible D)

end S8S10.PortOrigin.CompleteKeyReference
