import S8S10.CompleteKeyTraceCoverage
import S8S10.GeneralPortAllPlacements
import S8S10.OpenPlacementResult
import S8S10.GeneralPortRegression

namespace S8S10.PortOrigin.CompleteKeyTraceExample

open CompleteKeyReference (lift)
open CompleteKeyDecisions (Selects)
open CompleteKeySpecification (Halt)
open GatePlacementCoverage (core table entries cost finish fanCount)
open GroupedSelfLive (src closed nf)
open Schedule (Trace)
open SourceTableSemantics (Fires)
open TraceSourceJoin (contacts)

abbrev report := lift GeneralPortReference.meaning

/-- Each complete name projects to at most one older name. Confirmation
    therefore gives uniqueness even outside the example or on an unreachable key. -/
theorem consistent (a : Selects report t g k i) (b : Selects report t g k j) : i = j := by
  obtain ⟨xs,w,⟨p,hp,wp⟩,wi⟩ := a
  obtain ⟨ys,z,⟨q,hq,zq⟩,zj⟩ := b
  cases Option.some.inj (hp.symm.trans hq)
  exact PositiveReportSupport.consistent GeneralPortReference.raw ⟨xs,w,wp,wi⟩ ⟨ys,z,zq,zj⟩

/-- A whole-net halt with both kinds of fan interaction, for every APP/LAPP
    placement on the grouped self-application. The source proof of the
    selected bit is required at each contact of the actual frame sequence. -/
theorem halting (A : Placement) :
    ∃ z, finish A = some z ∧ Halt report A src z.past.reverse z ∧
      z.past.length = cost A ∧ Readback.graphRoot? (graphOf z.net) = some nf ∧
      (contacts [] z.past.reverse).length = fanCount (core A) ∧
      (contacts [] z.past.reverse).countP (fun c => !c.answer) = 1 := by
  obtain ⟨z,done_,native,stop,len,root,perm⟩ := GatePlacementCoverage.witness A
  have path := (CompleteKeyReference.traces GeneralPortReference.meaning closed).mpr
    ((SourceAllowedRuns.AgreesFrom.traces (GeneralPortAllPlacements.agrees A) .nil).mpr native)
  have counts := GatePlacementCoverage.table_properties (core A)
  refine ⟨z,done_,⟨path,(ref_terminal_iff _ _).mp stop⟩,len,root,?_,?_⟩
  · simpa only [entries,List.length_map] using perm.length_eq.trans counts.1
  · simpa only [entries,List.countP_map,Function.comp_def,GroupedResidualCertificate.entry] using
      (List.Perm.countP_eq (fun e => !e.2) perm).trans counts.2.1


namespace OpenBinding

open Source (openSource)
open FiniteSourceHistory (run initial)
open OpenPlacementResult (closed)
open OpenTerminalChoice (intended)
open PositiveReportSupport (OffDiagonal)
open ProducerBindingTransport (Key)
open FrontCopyFanHistory (compareRequests)

def checkpoint := (run (initial openSource) OpenLocalHistory.innerFirst).get (by decide +kernel)

def seen (g : Net Tag) (k : Key) (b : Bool) :=
  (PortHistoryDecoder.decode g k).any fun q =>
    BindingChoice.select (GeneralPortSnapshots.atState openSource checkpoint q).visible == some b

def safe (g : Net Tag) (k : Key) :=
  GeneralPortSnapshots.clear openSource g k &&
    (GeneralPortBaseSafety.checked openSource g k || GateLegacySeparation.checked openSource g k)

def tested (g : Net Tag) (k : Key) (b : Bool) :=
  (seen g k b && (!b || safe g k)) ||
    (if b then GateBaseCuts.diagonal openSource g k && GeneralPortSnapshots.clear openSource g k
     else GateBaseCuts.born openSource g k)

/-- For decoded contacts the same legal source checkpoint supplies all four
    cells. For an undecoded contact the separate birth and common-cut readers
    supply source evidence. Every ANN also excludes contrary off-diagonal rows. -/
theorem selected (ok : tested g k b = true) :
    SourceReportSchedules.Selects GeneralPortReference.meaning openSource g k b := by
  rcases Bool.or_eq_true_iff.mp ok with port | base
  · obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp port
    obtain ⟨q,dec,bit⟩ := (Option.any_eq_true ..).mp one
    obtain ⟨ps,hist,eq⟩ := GeneralPortSnapshots.legal q
      (show run (initial openSource) OpenLocalHistory.innerFirst = some checkpoint from (Option.some_get _).symm)
    have yes : SourceReportSchedules.Selects GeneralPortReference.extra openSource g k b :=
      (PortHistorySelection.raw_iff dec).mpr ⟨ps,checkpoint,hist,eq.symm ▸ beq_iff_eq.mp bit⟩
    cases b with
    | false => exact ReportUnionTrace.comm_iff.mpr (.inr (PositiveReportSupport.comm_iff.mpr yes))
    | true =>
      obtain ⟨next,old⟩ := Bool.and_eq_true_iff.mp (show safe g k = true from two)
      have prev : ¬ OffDiagonal SparseReferenceSchedules.raw openSource g k := by
        rcases Bool.or_eq_true_iff.mp old with t | t
        · exact GeneralPortBaseSafety.no_old_cross OpenPlacementResult.closed t
        · exact GateLegacySeparation.sound OpenPlacementResult.closed t
      exact ReportUnionTrace.ann_iff.mpr (.inr ⟨PositiveReportSupport.ann_iff.mpr
        ⟨yes,GeneralPortSnapshots.no_cross next⟩,prev⟩)
  · cases b with
    | false => exact (GeneralPortReference.preserve (GateBaseCuts.comm OpenPlacementResult.closed base) (fun h => Bool.noConfusion h) false).mpr rfl
    | true =>
      obtain ⟨d,clean⟩ := Bool.and_eq_true_iff.mp base
      exact (GeneralPortReference.preserve (GateBaseCuts.ann OpenPlacementResult.closed d)
        (fun _ => GeneralPortSnapshots.no_cross clean) true).mpr rfl

def inspect (g : Net Tag) := (ReferenceDriver.finish? compareRequests 40 ⟨g,[]⟩).any fun z =>
  let cs := contacts [] z.past.reverse
  (Readback.graphRoot? (graphOf z.net) == some intended) &&
    (cs.countP (fun c => !c.answer) == 1) && (2 ≤ cs.length && cs.length ≤ 4) &&
    (cs.all fun c => (ProducerBindingTransport.key c.state c.positive c.negative).any fun k => tested g k c.answer)

set_option maxRecDepth 200000
set_option maxHeartbeats 0 in
private theorem audited : (AffinePlacements.markings openSource).all
    (fun m => inspect (compileRoot (AffinePlacements.place m) openSource)) = true := by decide +kernel

theorem all_inputs (A : Placement) : inspect (compileRoot A openSource) = true := by
  obtain ⟨m,mem,same⟩ := AffinePlacements.covers openSource A
  exact same ▸ List.all_eq_true.mp audited m mem

/-- For the closed open-misbinding example, every placement has a complete-
    key source trace through all garbage collection to a real native halt.
    The root variable under the inner lambda still refers to that lambda. -/
theorem halting (A : Placement) :
    ∃ z, OpenPlacementResult.finish A = some z ∧ Halt report A openSource z.past.reverse z ∧
      21 ≤ z.past.length ∧ z.past.length ≤ 40 ∧ Readback.graphRoot? (graphOf z.net) = some intended ∧
      (contacts [] z.past.reverse).countP (fun c => !c.answer) = 1 ∧
      2 ≤ (contacts [] z.past.reverse).length ∧ (contacts [] z.past.reverse).length ≤ 4 := by
  obtain ⟨z,done_,lo,hi,_,_⟩ := OpenPlacementResult.certificate A
  have ok := all_inputs A
  unfold inspect at ok
  change (OpenPlacementResult.finish A).any _ = true at ok
  simp only [done_,Option.any_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨root,comm⟩,two,four⟩,all_⟩ := ok
  have path := LocalTerminalDriver.frames done_
  have term := (ref_terminal_iff _ _).mp (ReferenceDriver.sound done_).2
  refine ⟨z,done_,⟨(CompleteKeyReference.traces _ OpenPlacementResult.closed).mpr (SourceTableSemantics.realize path ?_),term⟩,
    lo,hi,root,comm,two,four⟩
  intro c mem
  obtain ⟨k,named,known⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp all_ c mem)
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (.nil (s := refInit A openSource)) path c mem
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
  exact selected known

open PortOrigin.Trace (openMeet openStart)

/-- The complete name of the five-step first meeting records two lambda spreads and four original source sites. -/
def firstName : CompleteMeetingKeys.Key :=
  let spread := actionOf .lam .dupNeg false
  (.output spread 2 (.input (.site [.arg] .syntax)) (.input (.site [.fn] (.fork []))),
   .output spread 3 (.input (.site [.arg,.body,.arg] .syntax)) (.input (.site [.arg,.body,.fn] (.fork []))))

theorem named : CompleteMeetingKeys.key openSource openMeet 18 23 = some firstName := by decide +kernel

theorem first_read (b : Bool) : Selects report openSource openStart.net firstName b ↔ b = false := by

  have j : SourceTableSemantics.Justifies (SourceReportSchedules.reader GeneralPortReference.meaning)
      openSource openMeet 18 23 b ↔ b = false :=
    GeneralPortRegression.open_first (Trace.open_reachable (fun _ _ _ => false)) Trace.open_no_earlier Trace.open_active
  have key := CompleteKeyDecisions.at_key (D := report) (d := b) named
  change SourceTableSemantics.Justifies _ _ _ _ _ _ ↔ Selects report openSource openStart.net firstName b at key
  rw [← key,← j]
  unfold SourceTableSemantics.Justifies
  exact exists_congr fun _ => exists_congr fun _ => and_congr_left fun _ => CompleteKeyReference.report_iff named

theorem first_reached : Schedule.Trace (SourceTableSemantics.Fires (CompleteKeyReference.reader report) openSource)
    openMeet.past.reverse openStart openMeet := by
  obtain ⟨fs,tr,_⟩ := (Trace.open_reachable (fun _ _ _ => false)).labels
  have hist : openMeet.past.reverse = fs := by simp [FixedReference.past_of_trace tr,openStart]
  rw [hist]
  apply SourceTableSemantics.realize tr
  intro c mem
  rw [←hist] at mem
  have empty : TraceSourceJoin.contacts [] openMeet.past.reverse = [] := rfl
  simp [openStart,empty] at mem


end OpenBinding

end S8S10.PortOrigin.CompleteKeyTraceExample
