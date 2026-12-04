import S8S10.ConfirmedMeetingChecks
import S8S10.GroupedSelfBlocked

namespace S8S10.PortOrigin.ConfirmedCoverageGap

open GroupedSelfLive (src place meeting)
open GroupedSelfBlocked (stop frames p n pair)
open SourceReportSchedules (Reports reader)
open SourceTableSemantics (Fires Justifies)
open ReachableSourceReference (closedInputs)
open LocalCutHistory (combined)
open PositiveReportSupport (confirmed)

set_option maxRecDepth 100000

/-- Neither next positive fan, which was created by COMM, has a window
    in the local cut decoder. No source search is needed for this fact. -/
theorem no_window (b : Bool) : LampingBinderCut.window GroupedSelfLive.start.net (pair b) = none := by
  apply Option.isNone_iff_eq_none.mp
  cases b <;> decide +kernel

theorem no_raw (b : Bool) (xs w) : ¬ combined src GroupedSelfLive.start.net (pair b) xs w := by
  rintro (old | ⟨old,_,_,_,win,_⟩)
  · exact GroupedSelfBlocked.no_report b xs w (.inl old)
  · simp [no_window] at win

theorem missing (b d : Bool) : ¬ Justifies (reader (confirmed combined)) src stop (p b) (n b) d := by
  rw [SharedInputGraphSpec.named _ (GroupedSelfBlocked.named b),show stop.initialNet = GroupedSelfLive.start.net by decide +kernel]
  exact fun ⟨xs,w,rd,_⟩ => no_raw b xs w rd.1

theorem path : Schedule.Trace (Fires (reader (confirmed combined)) src) frames GroupedSelfLive.start stop :=
  GroupedSelfBlocked.path_if _ (ConfirmedMeetingChecks.grouped.mpr rfl)

theorem deadlock :
    Schedule.MaximalRun (Schedule.Unlabelled (Fires (reader (confirmed combined)) src)) GroupedSelfLive.start (some (31,stop)) ∧
    HistoryOracle.LiveFan stop (p false) (n false) ∧ HistoryOracle.LiveFan stop (p true) (n true) :=
  ⟨.finite ((show frames.length = 31 by decide +kernel) ▸ path.steps)
    (GroupedSelfBlocked.terminal_if _ missing),GroupedSelfBlocked.live false,GroupedSelfBlocked.live true⟩

/-- Every report family with this decoder, merely filtered further, has
    the same coverage obstruction if it still permits the first COMM. -/
theorem not_covered_of {D : Reports}
    (first : Justifies (reader D) src meeting 20 25 false)
    (sub : ∀ xs w, D src GroupedSelfLive.start.net (pair false) xs w → combined src GroupedSelfLive.start.net (pair false) xs w) :
    ¬ SourceDecisionView.Covered (reader D) closedInputs := by
  intro all_
  let site : SourceDecisionView.Site (reader D) closedInputs :=
    ⟨place,src,GroupedSelfLive.closed,frames,stop,p false,n false,GroupedSelfBlocked.path_if _ first,GroupedSelfBlocked.live false⟩
  obtain ⟨d,hit⟩ := all_ site
  change Justifies (reader D) src stop (p false) (n false) d at hit
  rw [SharedInputGraphSpec.named _ (GroupedSelfBlocked.named false),show stop.initialNet = GroupedSelfLive.start.net by decide +kernel] at hit
  obtain ⟨xs,w,rd,_⟩ := hit
  exact no_raw false xs w (sub xs w rd)

theorem not_covered : ¬ SourceDecisionView.Covered (reader (confirmed combined)) closedInputs :=
  not_covered_of (ConfirmedMeetingChecks.grouped.mpr rfl) (fun _ _ h => h.1)

theorem not_reference (obs : ReferenceObservation) : ¬ PositiveReportSupport.Requirements combined obs :=
  fun h => not_covered (PositiveReportSupport.coverage_iff.mpr h.coverage)

theorem not_source_reference (obs : ReferenceObservation) : ¬ PositiveReportSupport.Requirements ConfirmedLampingSpec.sourceReports obs :=
  fun h => not_reference obs ((ConfirmedLampingSpec.requirements_iff obs).mpr h)

end S8S10.PortOrigin.ConfirmedCoverageGap
