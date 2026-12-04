import S8S10.SourceReadTotality
import S8S10.ForkChildWindow

namespace S8S10.PortOrigin.SourceReadBoundary

open ForkChildWindow (source)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal)
open SourceReadMachine (Justifies Fires)

def blocked := Nat.repeat (ReferenceDriver.tick compareRequests) 9 (refInit allLAPP source)
def move : PortOrigin.Trace.Move := ⟨16,8,.dupPos,.dupNeg⟩

private theorem closed : source.Closed := by
  simp [ForkChildWindow.source,ForkChildWindow.triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

private def observers : PublicPrefixReplay.Observers :=
  ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked :
    blocked.past.length = 9 ∧ (TraceSourceJoin.contacts [] blocked.past.reverse).isEmpty = true ∧
    First.moves blocked.net = [move] ∧
    (DynamicBinderMeeting.locate blocked 16 8).isNone = true ∧
    (FrozenFanContact.locate blocked 16 8).isNone = true ∧
    (GeneralIdentityBindings.locate blocked 16 8).isNone = true ∧
    PublicPrefixReplay.base observers blocked 16 8 = some false ∧
    BindingChoice.select (ForkChildWindow.table blocked 16 8) = some false := by decide +kernel

theorem length_eq : blocked.past.length = 9 := checked.1

theorem nativePrefix : Trace (RefFire compareRequests) blocked.past.reverse (refInit allLAPP source) blocked := by
  obtain ⟨_,reach⟩ := ReferenceDriver.repeat_prefix compareRequests 9 (refInit allLAPP source)
  obtain ⟨fs,path,_⟩ := reach.labels
  have hist : blocked.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
  simpa only [hist,List.reverse_reverse] using path

/-- Nine ordinary interactions reach this state under the strict reader.
    Their native trace contains no fan commitment requiring a source script. -/
theorem strictPrefix : Trace (Fires source) blocked.past.reverse (refInit allLAPP source) blocked := by
  apply (SourceReadMachine.explained_iff closed (.nil (s := refInit allLAPP source))).mpr
  refine ⟨nativePrefix,?_⟩
  have empty := List.isEmpty_iff.mp checked.2.1
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] blocked.past.reverse at mem
  simp [empty] at mem

theorem only_move : First.moves blocked.net = [move] := checked.2.2.1

theorem unsupported : DynamicBinderMeeting.locate blocked 16 8 = none ∧ FrozenFanContact.locate blocked 16 8 = none ∧
    GeneralIdentityBindings.locate blocked 16 8 = none :=
  ⟨Option.isNone_iff_eq_none.mp checked.2.2.2.1,Option.isNone_iff_eq_none.mp checked.2.2.2.2.1,
    Option.isNone_iff_eq_none.mp checked.2.2.2.2.2.1⟩

theorem no_read (xs table) : ¬ SourceBindingAgreement.Read source blocked 16 8 xs table := by
  rintro ⟨d,hit,_⟩
  cases d <;> simp [SourceBindingAgreement.Located,unsupported] at hit

theorem no_choice (b : Bool) : ¬ Justifies source blocked 16 8 b := by
  rintro ⟨xs,table,read,_⟩
  exact no_read xs table read

private theorem pairOf (h : RefFire o r f u) :
    (⟨f.positiveId,f.negativeId,f.action.positive,f.action.negative⟩ : PortOrigin.Trace.Move) ∈ First.moves r.net := by
  cases h with | fire act _ => exact (First.mem_moves ..).mpr act

private theorem actionOf_const (h : RefFire (fun _ _ _ => bit) r f u) :
    f.action = actionOf f.action.positive f.action.negative bit := by cases h; rfl

/-- Every candidate for a further strict step must use (16,8), whose
    three producer locators reject it before any source script is examined. -/
theorem strict_terminal : Terminal (fun r u => ∃ f, Fires source r f u) blocked := by
  rintro u ⟨f,⟨b,fire⟩,cert⟩
  have active := pairOf fire
  rw [only_move,List.mem_singleton] at active
  obtain ⟨hp,hn,ha,hb⟩ := PortOrigin.Trace.Move.mk.inj active
  have paired : f.action.pairing = some b := by
    rw [actionOf_const fire]
    change (actionOf f.action.positive f.action.negative b).pairing = some b
    rw [ha,hb]
    rfl
  exact no_choice b (hp ▸ hn ▸ cert b paired)

theorem available (o : Oracle) : RefFire o blocked (frameOf o blocked 16 8 .dupPos .dupNeg)
    (NativeCoverageTree.next o blocked move) :=
  NativeCoverageTree.next_fire (m := move) (only_move ▸ List.mem_cons_self)

theorem not_native_terminal (o : Oracle) : ¬ Terminal (RefStep o) blocked :=
  fun stop => stop _ ⟨_,available o⟩

theorem net_not_stopped : ReferenceCertificate.stopped blocked.net = false := by
  cases h : ReferenceCertificate.stopped blocked.net with
  | false => rfl
  | true => exact (not_native_terminal compareRequests ((ReferenceCertificate.stopped_iff ..).mp h)).elim

/-- The existing grouped source rectangle and the earlier public semantics
    both select COMM for this same waiting pair. -/
theorem rectangle (v : PublicPrefixReplay.Observers) :
    BindingChoice.select (ForkChildWindow.table blocked 16 8) = some false ∧
    PublicPrefixReplay.base v blocked 16 8 = some false := by
  obtain ⟨old,table⟩ := checked.2.2.2.2.2.2
  exact ⟨table,(PublicPrefixReplay.base_eq v observers closed nativePrefix.steps).trans old⟩

/-- FrontCopy can pay for an actual COMM at the decoded strict terminal. -/
theorem physical : Fire FrontCopyMachine.machine (graphOf (FrontCopyReplay.decode blocked))
    ⟨some (actionOf .dupPos .dupNeg false),0⟩
    (graphOf (FrontCopyReplay.decode (NativeCoverageTree.next compareRequests blocked move))) := by
  have live : HistoryOracle.LiveFan blocked 16 8 :=
    (First.mem_moves blocked.net move).mp (only_move ▸ List.mem_cons_self)
  have choice := PublicPrefixReplay.sound observers closed nativePrefix.steps live
    (show SourcePrefixReplay.semantic (PublicPrefixReplay.base observers) blocked 16 8 = some false by
      simp [SourcePrefixReplay.semantic,(rectangle observers).2])
  obtain ⟨_,g,_,_,rel⟩ := FrontCopyFanRefinement.refinement.replayTrace nativePrefix
    (FrontCopyFanRefinement.refinement.initial allLAPP source closed)
  have edge := FrontCopyReplay.native_step
    ((FrontCopyFanRefinement.fire_iff closed nativePrefix.steps).mp (available compareRequests))
    (FrontCopyAvailability.enabled_total g _ rel.1.2)
  simpa only [GroupedReferenceProjection.charge,frameOf,choice] using edge

/-- The terminal of the strict relation is reachable, yet the native net
    still admits a step for every total oracle. -/
theorem boundary :
    ∃ r fs, fs.length = 9 ∧ Trace (Fires source) fs (refInit allLAPP source) r ∧
      Terminal (fun v u => ∃ f, Fires source v f u) r ∧ ∀ o, ¬ Terminal (RefStep o) r :=
  ⟨blocked,blocked.past.reverse,by simpa using length_eq,strictPrefix,strict_terminal,not_native_terminal⟩

theorem incomplete : ¬ SourceReadTotality.Total allLAPP source := by
  intro total
  have live : HistoryOracle.LiveFan blocked 16 8 :=
    (First.mem_moves (m := move) _).mp (only_move ▸ List.mem_singleton_self _)
  obtain ⟨xs,rows,read⟩ := total strictPrefix live
  exact no_read xs rows read

end S8S10.PortOrigin.SourceReadBoundary
