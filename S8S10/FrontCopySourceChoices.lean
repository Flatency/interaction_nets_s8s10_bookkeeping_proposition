import S8S10.SourceChoiceReplay
import S8S10.CopyBoundCompleteness

namespace S8S10.PortOrigin.FrontCopySourceChoices

open FrontCopyFanHistory (advance history requestAt keyAt compareRequests)
open SiblingRequests (Siblings)
open SourceChoiceReplay (AgreesOnCovered RemainingAnswers)
open Schedule (Steps)

private theorem together (h : Siblings p n past) : history base past p = history base past n := by
  induction h with
  | @birth f past atB =>
    obtain ⟨pos,neg,ep,en⟩ := RepeatedRecognition.atBirth_layout.mp atB
    rw [ep,en]
    have a : ¬ f.before.nextId + 2 < f.before.nextId := by omega
    have b : ¬ f.before.nextId + 3 < f.before.nextId := by omega
    cases bit : f.action.pairing with
    | none => simp [history,advance,a,b,bit,pos,neg]
    | some d => cases d <;> simp [history,advance,a,b,bit,FrontCopyFanHistory.born]
  | keep live _ ih =>
    obtain ⟨pm,nm,px,py,nx,ny⟩ := live
    simpa [history,advance,Net.lt_nextId_of_mem pm,Net.lt_nextId_of_mem nm,px,py,nx,ny] using ih

theorem siblings (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) (h : Siblings p n r.past) :
    compareRequests r p n = true := by
  obtain ⟨d,found,_⟩ := FrontCopyFanHistory.represents ct pre live.2.1 (.inl rfl)
  have same : requestAt r p = requestAt r n := together h
  simp [compareRequests,keyAt,← same,found]

private theorem before (path : Steps (First.Before o) k r u)
    (startEq : history base r.past = ResidualRequests.history base r.past) :
    history base u.past = ResidualRequests.history base u.past := by
  induction path with
  | nil => exact startEq
  | @cons s v k u first _ ih =>
    apply ih
    obtain ⟨no,_,edge⟩ := first
    cases edge with
    | @fire i j a b rhs live _ =>
      have notBoth : ¬ (a = .dupPos ∧ b = .dupNeg) := by rintro ⟨rfl,rfl⟩; exact no i j live
      funext id
      simp only [history,ResidualRequests.history,startEq,advance,ResidualRequests.advance,frameOf,actionOf]
      simp [notBoth]

theorem first_open (path : Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (pair : HistoryOracle.LiveFan r p n) : compareRequests r p n = false := by
  have eq : requestAt r = ResidualRequests.requestAt r :=
    before (First.before_of_history path first) rfl
  simpa [compareRequests,keyAt,eq,ResidualRequests.compareRequests,ResidualRequests.keyAt] using
    OpenGroupedFirstChoice.candidate_comm path first pair

theorem covered : AgreesOnCovered compareRequests := by
  intro s r p n known dom
  obtain ⟨⟨_,_,pre⟩,exposed⟩ := known
  have ct : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  cases s with
  | repeated i | outerIdentity =>
    have birth := SiblingRequests.of_birthKey exposed.2
    exact (siblings (A := RepeatedTrace.placement) ct pre exposed.1 birth).trans
      (SiblingRequests.candidate_ann ct pre exposed.1 birth).symm
  | openCut =>
    exact (first_open pre exposed.2 exposed.1).trans
      (OpenGroupedFirstChoice.candidate_comm pre exposed.2 exposed.1).symm
  | binderCross =>
    obtain ⟨front,grouped⟩ := RepeatedBinderCandidates.comm pre exposed.1 exposed.2
    exact front.trans grouped.symm
  | useGrid _ => contradiction

/-- Existing driver soundness and bounded-copy completeness criteria now
    need source pairing evidence only outside the verified cases. -/
theorem meets_iff_remaining (remaining : Paired) (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) :
    MeetsSpec (SourceChoiceReplay.meaning remaining) (SourceChoiceReplay.extend provide compareRequests)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation RetainedRoot.physical
      (fun _ u => u) FrontCopyTerminal.fanObservation ↔
    RemainingAnswers remaining compareRequests ∧
      (∀ {A t k r}, t.Closed → ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
        ∃ v, FrontCopyTerminal.fanObservation.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) → FrontCopyFanRefinement.BoundedCopies allLAPP t) := by
  rw [SourceChoiceReplay.meets_iff_original provide covered,FrontCopyFanRefinement.meets_iff_copy_bound,
    SourceChoiceReplay.answers_iff covered]

end S8S10.PortOrigin.FrontCopySourceChoices
