import S8S10.MixedGroupedAlternative
import S8S10.ForcedTerminalChoice

namespace S8S10.PortOrigin.MixedTerminalDecision

open MixedGroupedCounterexample (placement source closed)
open MixedGroupedAlternative
open ResidualRequestReadback (observation)
open ResidualRequests (compareRequests)

private theorem common_request {r : RefState} {p n : Nat} (yes : compareRequests r p n = true) :
    ∃ key, ResidualRequests.keyAt r p = some key ∧ ResidualRequests.keyAt r n = some key := by
  cases a : ResidualRequests.keyAt r p <;> cases b : ResidualRequests.keyAt r n <;>
    simp [ResidualRequests.compareRequests,a,b] at yes
  exact ⟨_,rfl,congrArg some yes.symm⟩

theorem same_request : ∃ key, ResidualRequests.keyAt meet 93 = some key ∧
    ResidualRequests.keyAt meet 82 = some key := common_request choice.2.1

private theorem no_more (off : SoleFanAncestry.separate fs = true) :
    ∀ f ∈ fs, f.action.pairing = none := by
  intro f mem
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp off f mem)

/-- After the same 47 frames, the two possible patches each have a
    concrete completion. Neither tail consults the oracle again. -/
theorem ann_terminal (o : Oracle) (bit : o meet 93 82 = true) :
    Schedule.Trace (RefFire o)
        (frameOf compareRequests meet 93 82 .dupPos .dupNeg :: originalTailFrames) meet originalEnd ∧
      Schedule.Terminal (RefStep o) originalEnd :=
  ForcedTerminalChoice.terminal_continuation original_edge
    (congrArg some choice.2.1) original_tail (no_more original_off) original_halted bit

theorem comm_terminal (o : Oracle) (bit : o meet 93 82 = false) :
    Schedule.Trace (RefFire o)
        (frameOf altered meet 93 82 .dupPos .dupNeg :: changedTailFrames) meet changedEnd ∧
      Schedule.Terminal (RefStep o) changedEnd :=
  ForcedTerminalChoice.terminal_continuation changed_edge
    (congrArg some choice.2.2) changed_tail (no_more changed_off) changed_halted bit

/-- A sound oracle admitting this prefix must choose COMM here. The
    contradiction uses the two remaining real steps and their terminal
    observation; it does not assume the correctness of an alternative oracle. -/
theorem requires_comm (adequate : ReferenceAdequate meaning o observation)
    (atMeeting : Schedule.Steps (RefStep o) k (refInit placement source) meet) :
    o meet 93 82 = false := by
  cases bit : o meet 93 82 with
  | false => rfl
  | true =>
    exact False.elim ((ForcedTerminalChoice.excludes adequate closed atMeeting original_edge
      (congrArg some choice.2.1) original_tail (no_more original_off)
      original_halted original_bad) bit)

set_option maxRecDepth 100000 in
/-- The comparison is non-vacuous on both branches: identical request keys
    admit an ANN completion with no correct result and a COMM completion
    delivering the independently established normal form. -/
theorem outcomes :
    (∃ key, ResidualRequests.keyAt meet 93 = some key ∧ ResidualRequests.keyAt meet 82 = some key) ∧
    ∀ o : Oracle,
      (o meet 93 82 = true →
        ∃ r, Schedule.Steps (RefStep o) (1 + originalTailFrames.length) meet r ∧
          Schedule.Terminal (RefStep o) r ∧ ¬ ∃ v, observation.denotes r v ∧ source.NormalFormOf v) ∧
      (o meet 93 82 = false →
        ∃ r, Schedule.Steps (RefStep o) (1 + changedTailFrames.length) meet r ∧
          Schedule.Terminal (RefStep o) r ∧ observation.denotes r MixedGroupedCounterexample.nf) := by
  refine ⟨same_request,fun o => ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨tail,halt⟩ := ann_terminal o yes
    exact ⟨originalEnd,by rw [Nat.add_comm]; exact tail.steps,halt,original_bad⟩
  · intro no
    obtain ⟨tail,halt⟩ := comm_terminal o no
    exact ⟨changedEnd,by rw [Nat.add_comm]; exact tail.steps,halt,changed_read⟩

end S8S10.PortOrigin.MixedTerminalDecision
