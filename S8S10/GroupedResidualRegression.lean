import S8S10.GroupedResidualSeparation
import S8S10.ConfirmedCallReports

namespace S8S10.PortOrigin.GroupedResidualRegression

open SourceReportSchedules (Reports reader Selects)
open SourceTableSemantics (Fires Justifies)
open ProducerBindingTransport (key)
open GroupedResidualReports (interpretation)
open TerminalReportTables (Decisions)
open BinaryCopyExamples (openKey repKey)
open Schedule (Unlabelled Steps Trace MaximalRun)

abbrev prior := PositiveReportSupport.confirmed LocalCutHistory.combined

/-- This can also be used for later changes of report reader. Only keys on
    which the earlier reader actually had a choice must be preserved. -/
def Preserves (D E : Reports) (t : Term) (g : Net Tag) : Prop :=
  ∀ {k b}, (∃ d, Selects D t g k d) → (Selects E t g k b ↔ Selects D t g k b)

theorem preserves (ct : t.Closed) : Preserves prior interpretation t g := by
  rintro k b ⟨_,_,_,h,_⟩
  exact GroupedResidualSeparation.choices (GroupedResidualSeparation.at_old ct h.1)

theorem certificate (same : Preserves D E t (compileRoot A t)) (old : Decisions D A t fs z) :
    Decisions E A t fs z := by
  refine ⟨old.raw,old.terminal,fun c mem => ?_⟩
  obtain ⟨k,named,one⟩ := old.choices c mem
  exact ⟨k,named,fun _ => (same ⟨_,(one _).mpr rfl⟩).trans (one _)⟩

/-- On any previously certified closed input, all labelled schedules
    agree, including those that never choose the canonical next redex. -/
theorem schedules (ct : t.Closed) (same : Preserves D E t (compileRoot A t)) (old : Decisions D A t fs z) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader E) t) (Fires (reader D) t) := by
  intro n r pre f u
  have native := (SourceAllowedRuns.AgreesFrom.prefixes (old.agrees ct)).mp pre
  have base := RefState.initialNet_of_steps native
  apply and_congr_right
  rintro ⟨_,edge⟩
  apply forall_congr'; intro bit
  apply forall_congr'; intro found
  obtain ⟨c,mem,k,earlier,here⟩ := old.enabled ct native (SourcePrefixReplay.fan_active edge found)
  obtain ⟨_,named,one⟩ := old.choices c mem
  cases Option.some.inj (earlier.symm.trans named)
  rw [SharedInputGraphSpec.named _ here,SharedInputGraphSpec.named _ here,base]
  exact same ⟨_,(one _).mpr rfl⟩

theorem maximal_iff (ct : t.Closed) (old : Decisions prior A t fs z) :
    MaximalRun (Unlabelled (Fires (reader interpretation) t)) (refInit A t) out ↔
    MaximalRun (Unlabelled (Fires (reader prior) t)) (refInit A t) out :=
  SourceAllowedRuns.AgreesFrom.maximal (schedules ct (preserves ct) old)

/-- Both original regressions keep the unprojected, ordered report for
    each source script, including scripts that do not expose the site. -/
theorem open_rows : interpretation Source.openSource PortOrigin.Trace.openStart.net openKey ps w ↔
    BinderReferenceCalls.rows Source.openSource PortOrigin.Trace.openStart.net openKey ps w :=
  (GroupedResidualSeparation.confirmed_rows (GroupedResidualSeparation.open_key _)).trans ConfirmedCallReports.open_rows

theorem repeated_rows (b : Bool) : interpretation RepeatedSource.source RepeatedTrace.initial.net (repKey b) ps w ↔
    BinderReferenceCalls.rows RepeatedSource.source RepeatedTrace.initial.net (repKey b) ps w :=
  (GroupedResidualSeparation.confirmed_rows (GroupedResidualSeparation.rep_key _ b)).trans (ConfirmedCallReports.repeated_rows b)

end S8S10.PortOrigin.GroupedResidualRegression
