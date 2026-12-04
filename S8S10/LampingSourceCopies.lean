import S8S10.LampingFamilyAccess

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open Development (Marked)

/-- Retain each selected address from an arbitrary legal marked source
    script. This direction does not require a complete-family schedule. -/
theorem history_of_run (ran : FiniteSourceHistory.run s xs = some u) :
    ∃ past : Lambda.ParallelHistory (encode s.erase) (encode u.erase),
      past.derivation.paths = xs.map (List.map direction) := by
  induction xs generalizing s with
  | nil => cases ran; exact ⟨.nil _,rfl⟩
  | cons p ps ih =>
    obtain ⟨v,fire,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨tail,paths⟩ := ih rest
    refine ⟨.cons (Lambda.singleContraction (beta_at fire)) tail,?_⟩
    change [p.map direction] ++ tail.derivation.paths = _
    rw [paths]
    rfl

/-- One passive marking of the entire history yields the full finite list
    of descendants of each original redex. Reuse it for every root name. -/
theorem tracked_copies (past : Lambda.ParallelHistory src mid) :
    ∃ tracked, Lambda.Marked.History past.derivation.paths (Lambda.Marked.mark [] src) tracked ∧
      tracked.erase = mid ∧ ∀ old : Lambda.RedexOcc src,
        let ps := Lambda.Marked.tracePositions old.val tracked
        (∀ r : Lambda.RedexOcc mid, r.val ∈ ps ↔
          Lambda.FamilyEq ⟨src,.nil src,old⟩ ⟨mid,past,r⟩) ∧
        (ps ≠ [] → Lambda.CompleteFamilyStep past (developSelection ps mid)) := by
  obtain ⟨tracked,steps,endpoint⟩ := past.derivation.tracked
  refine ⟨tracked,steps,endpoint,fun old => ?_⟩
  let ps := Lambda.Marked.tracePositions old.val tracked
  have members (r : Lambda.RedexOcc mid) : r.val ∈ ps ↔
      Lambda.FamilyEq ⟨src,.nil src,old⟩ ⟨mid,past,r⟩ :=
    (past.derivation.residual_iff_tracking steps old r).symm.trans
      (Lambda.initial_family_iff old ⟨mid,past,r⟩).symm
  have valid (p : Lambda.Path) (mem : p ∈ ps) :
      ∃ z, Lambda.subtermAt mid p = some z ∧ Lambda.IsRedex z := by
    rw [← endpoint]
    exact Lambda.Marked.tracePositions_sound (steps.valid (Lambda.Marked.valid_mark [] src)) mem
  refine ⟨members,fun survives => ?_⟩
  obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil _ survives
  let r : Lambda.RedexOcc mid := ⟨p,valid p mem⟩
  have shared := (members r).mp mem
  exact ⟨valid,r,mem,fun s => (members s).trans ⟨fun h => shared.symm.trans h,fun h => shared.trans h⟩⟩

/-- Completeness of the preceding family history is sufficient to realize
    every nonempty original family as one next physical beta. No condition
    on the redexes belonging to the other families is needed. -/
theorem stages_of_history (closed : Lambda.Closed src)
    (past : Lambda.ParallelHistory src mid) (legal : Lambda.CompleteDerivation past) :
    ∃ tracked, Lambda.Marked.History past.derivation.paths (Lambda.Marked.mark [] src) tracked ∧
      tracked.erase = mid ∧ ∀ old : Lambda.RedexOcc src,
        let ps := Lambda.Marked.tracePositions old.val tracked
        ps ≠ [] → ∃ before after_,
          FamilyAccess src mid (Lambda.Marked.mark ps mid).dev.erase ps before after_ := by
  obtain ⟨tracked,steps,endpoint,families⟩ := tracked_copies past
  exact ⟨tracked,steps,endpoint,fun old nonempty =>
    realize_stage closed past legal _ ((families old).2 nonempty)⟩

end S8S10.PortOrigin.LampingProjection
