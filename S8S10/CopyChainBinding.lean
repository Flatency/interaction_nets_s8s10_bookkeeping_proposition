import S8S10.IdentityBindingRead
import S8S10.CopyChainWitness

namespace S8S10.PortOrigin.CopyChainBinding

open Development (Mark Marked)
open RepeatedEveryPrefix (sourceInput)
open RepeatedSource (markAt)
open RepeatedLocalHistory (binder occurrence subtree)
open CopyChainSource (Linked)

abbrev identityMark := IdentityBindingRead.identityMark
abbrev identityAt := IdentityBindingRead.identityAt

def requestAt (r : RefState) (node : Nat) (j : Bool) :=
  (Lineage.atPort sourceInput ⟨r⟩ node j).map Lineage.Port.request

/-- The first rewrite's two physical input branches determine the request
    inherited at both final fronts. Labels there give the actual marked
    binder and variable at the second source substitution. -/
structure Corresponds (parent : RefState) (fp fn_ : Nat) (r : RefState) (p n : Nat)
    (w : RepeatedBinderHistory.Window) (part : Marked) (i j : Bool) : Prop where
  parentUse : (do
    let call ← RepeatedBinderPorts.positive parent fp i
    let use ← RepeatedBinderPorts.negative parent fn_ j
    return Lineage.inserted call use) = markAt w.term (RepeatedBinderHistory.expected i j).occurrence
  positiveUse : requestAt r p j = markAt w.term (RepeatedBinderHistory.expected i j).occurrence
  negativeUse : requestAt r n j = markAt w.term (RepeatedBinderHistory.expected i j).occurrence
  binderMark : identityAt r p j = markAt part (binder j)
  variableMark : identityAt r n j = markAt part (occurrence j)
  lexical : Source.binderAt part.erase (occurrence j) = some (binder j)

/-- Identify the two actual frames (and the wait between them) in the
    physical trace, and the corresponding windows of the same source run. -/
theorem composed (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (chain : CopyChain.Chain r p n i) (seen : RepeatedHistoryMeeting.Seen moves i part) :
    ∃ later spread between comm older before cut after_ s t redex w,
      r.past = later ++ spread :: (between ++ comm :: older) ∧
      (∀ f ∈ later, RepeatedRecognition.survived f p n) ∧
      RepeatedRecognition.atBirth spread p n ∧
      (∀ f ∈ between, CopyChain.Kept f spread.negativeId) ∧
      CopyChain.Produced comm older spread.negativeId i ∧
      moves = [] :: (before ++ cut :: after_) ∧
      RepeatedBinderHistory.window moves (RepeatedBinderHistory.positive i) = some w ∧
      FiniteSourceHistory.run RepeatedSource.afterOuter before = some s ∧
      FiniteSourceHistory.step s cut = some t ∧ subtree s cut = some redex ∧ subtree t cut = some part ∧
      ∀ j, Linked w redex part i j ∧
        Corresponds ⟨comm.before,older⟩ comm.positiveId comm.negativeId r p n w part i j := by
  obtain ⟨later,spread,history,past,survived,birth,_,fork⟩ := CopyChain.detect_iff.mp chain
  obtain ⟨between,comm,older,rfl,kept,produced⟩ := CopyChain.forkFrom_iff.mp fork
  obtain ⟨before,cut,after_,s,t,script,run,step,_,redex,out,_⟩ := CopyChainSource.ordered_event seen
  refine ⟨later,spread,between,comm,older,before,cut,after_,s,t,_,_,past,survived,birth,kept,produced,
    script,CopyChainSource.first_window seen i,run,step,redex,out,?_⟩
  intro j
  have linked := CopyChainSource.linked_at_shape seen j
  obtain ⟨pos,neg⟩ := CopyChain.ports pre chain j
  obtain ⟨binderMark,variableMark,owner⟩ := CopyChainSource.descendant_marks seen j
  refine ⟨linked, ⟨?_,?_,?_,?_,?_,owner⟩⟩
  · rw [(RepeatedBinderPorts.marks produced.2.2 i).1,(RepeatedBinderPorts.marks produced.2.2 j).2,
      linked.useMark]
    rfl
  · unfold requestAt
    rw [pos,linked.useMark]
    rfl
  · unfold requestAt
    rw [neg,linked.useMark]
    rfl
  · unfold identityAt IdentityBindingRead.identityAt
    rw [pos,binderMark]
    rfl
  · unfold identityAt IdentityBindingRead.identityAt
    rw [neg,variableMark]
    rfl

open HistoryOracle.CopyChainWitness in
/-- Nonvacuity with both physical and both source orders, including all
    four branch comparisons. Neither run has to continue to a normal form. -/
theorem opposite_orders (i : Bool) :
    ∃ a b, RepeatedHistoryMeeting.Seen (CopyChainSource.movesInOrder false) i a ∧
      RepeatedHistoryMeeting.Seen (CopyChainSource.movesInOrder true) i b ∧
      ∀ j l, RepeatedHistoryMeeting.probe a (terminal false) (pos false i) (neg false i) j l =
        some (if j == l then [(occurrence l,binder j)] else []) ∧
        RepeatedHistoryMeeting.probe a (terminal false) (pos false i) (neg false i) j l =
          RepeatedHistoryMeeting.probe b (terminal true) (pos true i) (neg true i) j l := by
  obtain ⟨a,ha,_⟩ := CopyChainSource.opposite_orders false i
  obtain ⟨b,hb,_⟩ := CopyChainSource.opposite_orders true i
  exact ⟨a,b,ha,hb,fun j l =>
    ⟨CopyChain.wires (HistoryOracle.replay_verified (endpoint_reachable false) (fun _ _ _ => false))
      (chain false i) ha j l, swapped_wires ha hb j l⟩⟩

end S8S10.PortOrigin.CopyChainBinding
