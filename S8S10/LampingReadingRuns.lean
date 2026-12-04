import S8S10.LampingReadingSpec

namespace S8S10.PortOrigin.LampingReadingSpec

open Schedule (Steps Trace Unlabelled MaximalRun)

/-- One preference realizes the entire infinite run, with the same frame
    at each step. The witness for round i is addressed by the length of the
    structural history. No normal form or compactness assumption is used. -/
theorem realize_infinite (ct : t.Closed) {states : Nat → RefState} {frames : Nat → Frame}
    (init : states 0 = refInit A t) (run : ∀ i, PermittedFire t (states i) (frames i) (states (i+1))) :
    ∃ prefer, ∀ i, RefFire (select prefer) (states i) (frames i) (states (i+1)) := by
  let prefer : Oracle := fun r _ _ => (frames r.past.length).action.pairing.getD false
  refine ⟨prefer,?_⟩
  have depth (i : Nat) : (states i).past.length = i := by
    induction i with
    | zero => rw [init]; rfl
    | succ i ih =>
      obtain ⟨o,fire⟩ := (run i).1
      have hist : (states (i+1)).past = frames i :: (states i).past := by
        simpa using FixedReference.past_of_trace (Schedule.Trace.cons fire .nil)
      simp [hist,ih]
  have go (i : Nat) (pre : Steps (RefStep (select prefer)) i (refInit A t) (states i)) :
      RefFire (select prefer) (states i) (frames i) (states (i+1)) := by
    obtain ⟨⟨o,raw⟩,fits⟩ := run i
    apply switch_at raw
    intro d bit
    have chosen : prefer (states i) (frames i).positiveId (frames i).negativeId = d := by
      simp [prefer,depth,bit]
    exact (follows (RefState.source_of_steps ct pre) (chosen ▸ fits d bit)).trans chosen
  have prefixPath (i : Nat) : Steps (RefStep (select prefer)) i (refInit A t) (states i) := by
    induction i with
    | zero => rw [init]; exact .nil
    | succ i ih => exact ih.snoc ⟨_,go i ih⟩
  exact fun i => go i (prefixPath i)

/-- Exact maximal-run semantics under coverage, including the outcome
    representing divergence. Finite outcomes retain both interaction count
    and complete final reference state. -/
theorem maximal_iff_selection (feasible : Feasible) (ct : t.Closed) :
    MaximalRun (Unlabelled (PermittedFire t)) (refInit A t) out ↔
      ∃ prefer, MaximalRun (RefStep (select prefer)) (refInit A t) out := by
  constructor
  · intro h
    cases h with
    | finite path halt =>
      obtain ⟨fs,tr,rfl⟩ := path.labels
      obtain ⟨prefer,replay⟩ := realize_trace ct tr
      exact ⟨prefer,.finite replay.steps ((ref_terminal_iff _ _).mpr ((terminal_iff_clear feasible ct path).mp halt))⟩
    | infinite h =>
      obtain ⟨states,init,steps⟩ := h
      let frames (i : Nat) := Classical.choose (steps i)
      have run (i : Nat) : PermittedFire t (states i) (frames i) (states (i+1)) := Classical.choose_spec (steps i)
      obtain ⟨prefer,replay⟩ := realize_infinite ct init run
      exact ⟨prefer,.infinite ⟨states,init,fun i => ⟨frames i,replay i⟩⟩⟩
  · rintro ⟨prefer,h⟩
    cases h with
    | finite path halt =>
      obtain ⟨fs,tr,rfl⟩ := path.labels
      have legal := (permits_trace (respects_select feasible prefer) ct .nil tr).steps
      exact .finite legal ((terminal_iff_clear feasible ct legal).mpr ((ref_terminal_iff _ _).mp halt))
    | infinite h =>
      obtain ⟨states,init,steps⟩ := h
      have prefixPath (i : Nat) : Steps (RefStep (select prefer)) i (refInit A t) (states i) := by
        induction i with
        | zero => rw [init]; exact .nil
        | succ i ih => exact ih.snoc (steps i)
      refine .infinite ⟨states,init,fun i => ?_⟩
      obtain ⟨f,fire⟩ := steps i
      have tr : Trace (RefFire (select prefer)) [f] (states i) (states (i+1)) := .cons fire .nil
      have legal := permits_trace (respects_select feasible prefer) ct (prefixPath i) tr
      cases legal with | cons edge tail => cases tail; exact ⟨_,edge⟩

end S8S10.PortOrigin.LampingReadingSpec
