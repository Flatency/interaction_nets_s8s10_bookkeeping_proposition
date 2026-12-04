import S8S10.Machine

namespace S8S10

private theorem fire_congr (h : RefFire o r f t) (agree : o' r = o r) : RefFire o' r f t := by
  cases h with
  | @fire i j a b rhs act patch =>
    have eq := congrFun (congrFun agree i) j
    have result := RefFire.fire (oracle := o') act (eq ▸ patch)
    simpa only [frameOf,eq] using result

private theorem step_length (edge : RefStep o r u) : u.past.length = r.past.length+1 := by
  obtain ⟨_,fire⟩ := edge
  cases fire
  rfl

private theorem history_length (steps : Schedule.Steps (RefStep o) k r t) :
    t.past.length = r.past.length + k := by
  induction steps with
  | nil => rfl
  | cons edge _ ih => rw [ih,step_length edge]; omega

private theorem replace_oracle (steps : Schedule.Steps (RefStep o) k r t)
    (agree : ∀ v : RefState, r.past.length ≤ v.past.length → v.past.length < t.past.length → o' v = o v) :
    Schedule.Steps (RefStep o') k r t := by
  induction steps with
  | nil => exact .nil
  | @cons r u k t edge tail ih =>
    have next := step_length edge
    have finish := history_length tail
    obtain ⟨f,h⟩ := edge
    exact .cons ⟨f,fire_congr h (agree r (Nat.le_refl _) (by omega))⟩
      (ih fun v low high => agree v (by omega) high)

/-- Join two actual finite runs that may use different reference oracles.
    The history length puts every executed frame on exactly one side of
    the cut, so its native action and successor are preserved. -/
theorem join_reference_runs (pre : Schedule.Steps (RefStep o) i a b)
    (post : Schedule.Steps (RefStep q) j b c) :
    ∃ o', Schedule.Steps (RefStep o') (i+j) a c := by
  let o' : Oracle := fun v => if v.past.length < b.past.length then o v else q v
  have left := replace_oracle (o' := o') pre (fun _ _ lt => if_pos lt)
  have right := replace_oracle (o' := o') post (fun _ ge _ => if_neg (Nat.not_lt.mpr ge))
  refine ⟨o',?_⟩
  clear pre post
  induction left with
  | nil => simpa using right
  | cons first _ ih => simpa only [Nat.succ_add] using (Schedule.Steps.cons first (ih right))

end S8S10
