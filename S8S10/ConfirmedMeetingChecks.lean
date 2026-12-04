import S8S10.ConfirmedLampingSpec
import S8S10.GroupedSelfConsequences
import S8S10.MandatoryCopyRepair
import S8S10.InitialPositiveEnvelope

namespace S8S10.PortOrigin.ConfirmedMeetingChecks

open SourceReportSchedules (Selects reader)
open SourceTableSemantics (Justifies)
open PositiveReportSupport (confirmed)
open LocalCutHistory (combined)

private theorem old_live (b : Bool) :
    Selects combined GroupedSelfLive.src GroupedSelfLive.start.net GroupedSelfLive.pair b := by
  apply (LocalCutHistory.old_preserved GroupedSelfLive.closed (Readback.graphInput_compile _ GroupedSelfLive.closed)
    ⟨false,GroupedSelfLive.union_conflict.1⟩).mpr
  cases b with
  | false => exact GroupedSelfLive.union_conflict.1
  | true => exact GroupedSelfLive.union_conflict.2

/-- No oracle is needed for this six-step prefix. A later source script at
    the same producer pair actually exhibits a positive off-diagonal cell. -/
theorem grouped : Justifies (reader (confirmed combined)) GroupedSelfLive.src
    GroupedSelfLive.meeting 20 25 d ↔ d = false := by
  rw [SharedInputGraphSpec.named _ GroupedSelfLive.named,
    RefState.initialNet_of_steps (GroupedSelfLive.reached (fun _ _ _ => false))]
  have comm := PositiveReportSupport.comm_iff.mpr (old_live false)
  exact ⟨fun h => PositiveReportSupport.consistent combined h comm,fun h => h ▸ comm⟩

/-- The graph normalizer gives an independent expected value. The old
    source reports admit an actual whole-net halt at which the retained
    observer has no value at all. The replacement excludes its first ANN. -/
theorem wrong_branch :
    (∃ h, NeededResultSpec.result GroupedSelfLive.closed h = LampingProjection.encode GroupedSelfLive.nf) ∧
    Schedule.MaximalRun (Schedule.Unlabelled GroupedSelfConsequences.fires) GroupedSelfLive.start
      (some (35,GroupedSelfConsequences.last true)) ∧
    (¬ ∃ v, ResidualRequestReadback.observation.denotes (GroupedSelfConsequences.last true) v) ∧
    (∀ dst, ¬ SourceTableSemantics.Fires (reader (confirmed combined)) GroupedSelfLive.src
      GroupedSelfLive.meeting (GroupedSelfConsequences.frame true) dst) := by
  refine ⟨(NeededResultSpec.graph_result_iff GroupedSelfLive.closed).mp
    ((LampingProjection.lampingResult_iff GroupedSelfLive.closed).mpr GroupedSelfLive.normalized),
    GroupedSelfConsequences.ann_maximal,GroupedSelfConsequences.wrong_halt.2.2.2,?_⟩
  intro dst step
  exact Bool.noConfusion (grouped.mp (step.2 true rfl))

/-- Full lists of occurrence/owner marks and their order survive in this
    example. This quantifies every finite source script at the waiting key. -/
theorem mandatory_rows : confirmed combined MandatoryCopyGap.source MandatoryCopyGap.g
    MandatoryCopyGap.producer xs w ↔ xs = MandatoryCopyRepair.pre ++ [[]] ∧ w = MandatoryCopyRepair.table := by
  constructor
  · exact fun h => MandatoryCopyRepair.exact_report.mp h.1
  · intro h
    refine ⟨MandatoryCopyRepair.exact_report.mpr h,?_⟩
    intro ys z rd
    rw [(MandatoryCopyRepair.exact_report.mp rd).2,h.2]
    exact fun _ _ e => e

theorem mandatory : Justifies (reader (confirmed combined)) MandatoryCopyGap.source
    MandatoryCopyGap.endpoint 16 27 d ↔ d = true := by
  rw [SharedInputGraphSpec.named _ MandatoryCopyGap.named,RefState.initialNet_of_steps (MandatoryCopyGap.raw 11).steps]
  constructor
  · exact fun h => MandatoryCopyRepair.choice.mp (PositiveReportSupport.forget h)
  · rintro rfl
    exact ⟨_,_,mandatory_rows.mpr ⟨rfl,rfl⟩,by decide +kernel⟩

/-- Both sites are genuinely reachable under the very reader being tested. -/
theorem witnesses :
    (Schedule.Trace (SourceTableSemantics.Fires (reader (confirmed combined)) GroupedSelfLive.src)
       GroupedSelfLive.meeting.past.reverse GroupedSelfLive.start GroupedSelfLive.meeting ∧
     HistoryOracle.LiveFan GroupedSelfLive.meeting 20 25 ∧
     ∀ d, Justifies (reader (confirmed combined)) GroupedSelfLive.src GroupedSelfLive.meeting 20 25 d ↔ d = false) ∧
    (Schedule.Trace (SourceTableSemantics.Fires (reader (confirmed combined)) MandatoryCopyGap.source)
       MandatoryCopyGap.frames MandatoryCopyGap.seed MandatoryCopyGap.endpoint ∧
     HistoryOracle.LiveFan MandatoryCopyGap.endpoint 16 27 ∧
     ∀ d, Justifies (reader (confirmed combined)) MandatoryCopyGap.source MandatoryCopyGap.endpoint 16 27 d ↔ d = true) :=
  ⟨⟨GroupedSelfLive.legal _,GroupedSelfLive.live,fun _ => grouped⟩,
   ⟨InitialPositiveEnvelope.legal,MandatoryCopyGap.live,fun _ => mandatory⟩⟩

end S8S10.PortOrigin.ConfirmedMeetingChecks
