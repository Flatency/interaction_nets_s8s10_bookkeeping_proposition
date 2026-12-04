import S8S10.Machine

namespace S8S10

/-- Split the physical log at any selected frame. Recover both reachability
    of its pre-state and the actual native rewrite recorded there. -/
theorem refFire_at_history (prefixRun : Schedule.Steps (RefStep o) k ⟨g, []⟩ r)
    (atFrame : r.past = newer ++ f :: older) :
    ∃ m u, Schedule.Steps (RefStep o) m ⟨g, []⟩ ⟨f.before, older⟩ ∧
      RefFire o ⟨f.before, older⟩ f u := by
  let Recorded (s : RefState) := ∀ a h b, s.past = a ++ h :: b →
    ∃ m u, Schedule.Steps (RefStep o) m ⟨g, []⟩ ⟨h.before, b⟩ ∧ RefFire o ⟨h.before, b⟩ h u
  have go {v w n} (steps : Schedule.Steps (RefStep o) n v w) :
      ∀ {l}, Schedule.Steps (RefStep o) l ⟨g, []⟩ v → Recorded v → Recorded w := by
    induction steps with
    | nil => exact fun _ h => h
    | cons edge _ ih =>
      intro l pre prev
      obtain ⟨last,fire⟩ := edge
      apply ih (pre.snoc ⟨last,fire⟩)
      cases fire with
      | fire enabled patch =>
        intro a h b eq
        cases a with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          exact ⟨_,_,pre,.fire enabled patch⟩
        | cons first rest =>
          exact prev rest h b (List.cons.inj eq).2
  have initial : Recorded ⟨g, []⟩ := by
    intro a h b eq
    cases a <;> contradiction
  exact go prefixRun .nil initial _ _ _ atFrame

end S8S10
