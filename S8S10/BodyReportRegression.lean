import S8S10.BodyReportExtension

namespace S8S10.PortOrigin.BodyReportRegression

open BodyReportExtension (meaning)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires)
open GroupedSelfConsequences (seed)
open BinaryCopyExamples (openKey repKey)
open Schedule (Unlabelled MaximalRun)

theorem mixed_certificate : TerminalReportTables.Decisions meaning GroupedSelfLive.place GroupedSelfLive.src
    (GroupedSelfConsequences.frames false) (GroupedSelfConsequences.last false) :=
  BodyReportExtension.certificate GroupedSelfLive.closed GroupedResidualReports.certificate

/-- Every maximal schedule for the original mixed translation has the
    original 37 interactions, root term, and observational denotation. -/
theorem mixed (path : MaximalRun (Unlabelled (Fires (reader meaning) GroupedSelfLive.src)) seed out) :
    ∃ z, out = some (37,z) ∧ Readback.graphRoot? (graphOf z.net) = some GroupedSelfLive.nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = GroupedSelfLive.nf :=
  GroupedResidualReports.maximal ((SourceAllowedRuns.AgreesFrom.maximal
    (BodyReportExtension.schedules GroupedSelfLive.closed GroupedResidualReports.certificate)).mp path)

private theorem missing (off : EagerBodyPins.shape k = none) (g : Net Tag) : EagerBodyPins.decode g k = none := by
  simp [EagerBodyPins.decode,EagerBodyPins.geometry,off]

theorem open_rows : meaning Source.openSource PortOrigin.Trace.openStart.net openKey ps w ↔
    BinderReferenceCalls.rows Source.openSource PortOrigin.Trace.openStart.net openKey ps w :=
  (BodyReportExtension.confirmed_at_none (missing (by decide +kernel) _)).trans GroupedResidualRegression.open_rows

theorem repeated_rows (b : Bool) : meaning RepeatedSource.source RepeatedTrace.initial.net (repKey b) ps w ↔
    BinderReferenceCalls.rows RepeatedSource.source RepeatedTrace.initial.net (repKey b) ps w :=
  (BodyReportExtension.confirmed_at_none (missing (by cases b <;> decide +kernel) _)).trans (GroupedResidualRegression.repeated_rows b)

end S8S10.PortOrigin.BodyReportRegression
