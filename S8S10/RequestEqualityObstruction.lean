import S8S10.MixedOpenReadback
import S8S10.SecondMeetingBinding

namespace S8S10.PortOrigin.RequestEqualityObstruction

open SecondMeetingBinding (Site)
open ResidualRequests (compareRequests)

private def grid : Site := .grid false
private abbrev repeated := FirstCommSeed.state false
private abbrev mixed := MixedGroupedAlternative.meet

/-- Both lookups succeeded on each side; equality of two missing entries
    could not account for either comparison. -/
theorem equal_keys :
    (∃ key, ResidualRequests.keyAt repeated (grid.pos false) = some key ∧
      ResidualRequests.keyAt repeated (grid.neg false) = some key) ∧
    (∃ key, ResidualRequests.keyAt mixed 93 = some key ∧ ResidualRequests.keyAt mixed 82 = some key) := by
  refine ⟨?_,MixedTerminalDecision.same_request⟩
  have path := HistoryOracle.replay_verified
    (HistoryOracle.RepeatedBinderRuns.ninth_comm false).2.2 (fun _ _ _ => false)
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  unfold ResidualRequests.keyAt
  rw [NativeResidualRequests.requestAt_history closed path]
  exact ⟨(.source [.fn],RepeatedSource.siteF true),by decide +kernel⟩

/-- No Boolean re-interpretation of equality of request keys agrees with
    the independently observed bindings at both of these reached prefixes. -/
theorem equality_only_fails (policy : Bool → Bool) :
    ¬ (PreservesBinding (BindingChoice.binding
          (grid.probe RepeatedBinderHistory.defaultMoves repeated (grid.pos false) (grid.neg false)))
        (policy (compareRequests repeated (grid.pos false) (grid.neg false))) ∧
       PreservesBinding (BindingChoice.binding (MixedOpenSourceWires.probe MixedPartialExposure.exposed))
        (policy (compareRequests mixed 93 82))) := by
  obtain ⟨⟨ka,a,b⟩,_⟩ := equal_keys
  have yes : compareRequests repeated (grid.pos false) (grid.neg false) = true := by
    simp [compareRequests,a,b]
  have first := SecondMeetingBinding.requires_ann false grid
    (Schedule.Trace.nil (E := RefFire (fun _ _ _ => false))) rfl grid.defaultSeen
  have second := ((BindingChoice.select_eq_some_iff ..).mp MixedOpenReadback.before_normal_form.2.2.1).2
  rw [yes,MixedGroupedAlternative.choice.2.1]
  rintro ⟨ann,comm⟩
  exact Bool.noConfusion (((first _).mp ann).symm.trans ((second _).mp comm))

end S8S10.PortOrigin.RequestEqualityObstruction
