import S8S10.GroupedResidualReports

namespace S8S10.PortOrigin.GroupedEagerResidualGap

open HiddenCutGap (eager)
open GroupedSelfLive (src closed)
open FrontCopyFanHistory (compareRequests)
open SourceReportSchedules (Selects reader)
open SourceTableSemantics (Fires Justifies)
open GroupedResidualReports (interpretation)
open ProducerBindingTransport (key)
open Schedule (Trace)

set_option maxRecDepth 100000
set_option maxHeartbeats 9000000

abbrev seed := refInit eager src
abbrev g := compileRoot eager src
def atStep (n : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) n seed
abbrev stop := atStep 13
abbrev frames := stop.past.reverse
def producer := (key stop 40 27).get (by decide +kernel)
theorem named : key stop 40 27 = some producer := (Option.some_get _).symm

theorem native (n : Nat) : Trace (RefFire compareRequests) (atStep n).past.reverse seed (atStep n) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests n seed
  obtain ⟨fs,path,_⟩ := pre.labels
  change Trace (RefFire compareRequests) fs seed (atStep n) at path
  have hist : (atStep n).past = fs.reverse := by simpa only [seed,refInit,List.append_nil] using FixedReference.past_of_trace path
  exact (show (atStep n).past.reverse = fs from (congrArg List.reverse hist).trans (List.reverse_reverse _)).symm ▸ path

theorem first_at : key (atStep 12) 26 37 = some GroupedSelfLive.pair ∧
    GroupedLambdaSockets.fromKey g GroupedSelfLive.pair = some GroupedSelfLive.tickets := by decide +kernel

/-- The grouped input tickets and the source script are unchanged under
    the eager placement. Its complete four-positive table confirms COMM. -/
theorem first_report : BinderSubtreeReference.graphRows src g GroupedSelfLive.pair
    (GroupedSelfLive.script false) (GroupedSelfLive.table false) := by
  obtain ⟨ts,a,s,named_,ran,seen,cells⟩ := GroupedSelfLive.graph_evidence false
  cases Option.some.inj (named_.symm.trans GroupedSelfLive.decoded)
  exact ⟨_,a,s,first_at.2,ran,seen,cells⟩

theorem first_choice : Selects interpretation src g GroupedSelfLive.pair false :=
  PositiveReportSupport.comm_iff.mpr ⟨_,_,Or.inl (Or.inl (Or.inl (Or.inl (Or.inr first_report)))),
    GroupedSelfLive.choice false⟩

theorem prior : frames.length = 13 ∧
    (TraceSourceJoin.contacts [] frames).map (fun c => (c.positive,c.negative,c.answer,key c.state c.positive c.negative)) =
      [(26,37,false,some GroupedSelfLive.pair)] := by decide +kernel

/-- Check every earlier commitment on this prefix against its own key
    and the original graph of the state in which the commitment was made. -/
theorem legal : Trace (Fires (reader interpretation) src) frames seed stop := by
  apply SourceTableSemantics.realize (native 13)
  intro c inside
  change c ∈ TraceSourceJoin.contacts [] frames at inside
  have mem := List.mem_map_of_mem (f := fun d : SourceHistoryJoin.Contact =>
      (d.positive,d.negative,d.answer,key d.state d.positive d.negative)) inside
  rw [prior.2,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at mem
  obtain ⟨_,_,bit,name⟩ := mem
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil (native 13) c inside
  rw [SharedInputGraphSpec.named _ name,RefState.initialNet_of_steps pre,bit]
  exact first_choice

theorem live : HistoryOracle.LiveFan stop 40 27 := by decide +kernel

/-- The positive endpoint comes from the same COMM slot as the first
    mixed-placement residual. The negative endpoint is the body front
    of the original argument lambda, before the crossed gate lambda. -/
theorem shape : producer.1 = (GroupedResidualPins.sourceTree false).1 ∧
    producer.2 = .output (actionOf .lam .dupNeg false) 3 (.input (.lambda [.arg]))
      (.input (.fork [.fn] (GroupedResidualPins.outerUse true))) := by decide +kernel

theorem misses : ReturnCoverageAudit.missing src g producer = true ∧
    (DynamicCopySockets.pin g producer.1 false).isNone = true ∧
    (LampingBinderCut.window g producer).isNone = true ∧
    (GroupedResidualPins.decode g producer).isNone = true := by decide +kernel

/-- Even a table that fails to select either patch would need a
    successful decoder. All constituent readers fail before that point. -/
theorem no_raw (xs w) : ¬ GroupedResidualReports.raw src g producer xs w := by
  obtain ⟨old,pin,window_,new_⟩ := misses
  rintro (((early|copy)|local_)|residual)
  · exact ReturnCoverageAudit.missing_no_report closed old early
  · obtain ⟨present,_⟩ := CopiedPinSeparation.pins_defined copy false false
    simp [Option.isNone_iff_eq_none.mp pin] at present
  · obtain ⟨_,_,_,_,found,_⟩ := local_
    simp [found] at window_
  · obtain ⟨_,_,found,_⟩ := residual
    simp [found] at new_

theorem no_report (xs w) : ¬ interpretation src g producer xs w := fun h => no_raw xs w h.1

theorem no_answer (d : Bool) : ¬ Justifies (reader interpretation) src stop 40 27 d := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (native 13).steps]
  exact fun ⟨xs,w,report,_⟩ => no_report xs w report

theorem not_covered : ¬ SourceDecisionView.Covered (reader interpretation) ReachableSourceReference.closedInputs := by
  intro cover
  let site : SourceDecisionView.Site (reader interpretation) ReachableSourceReference.closedInputs :=
    ⟨eager,src,closed,frames,stop,40,27,legal,live⟩
  obtain ⟨d,ok⟩ := cover site
  exact no_answer d ok

theorem no_requirements (obs : ReferenceObservation) :
    ¬ PositiveReportSupport.Requirements GroupedResidualReports.raw obs :=
  fun h => not_covered (PositiveReportSupport.coverage_iff.mpr h.coverage)

end S8S10.PortOrigin.GroupedEagerResidualGap
