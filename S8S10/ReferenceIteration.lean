import S8S10.ReferenceDriver

namespace S8S10.ReferenceDriver

def tick (o : Oracle) (r : RefState) := (next o r).getD r

theorem repeat_steps (o : Oracle) (n : Nat) (s : RefState)
    (enabled : ∀ k, k < n → (next o (Nat.repeat (tick o) k s)).isSome = true) :
    Schedule.Steps (RefStep o) n s (Nat.repeat (tick o) n s) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp (enabled n (Nat.lt_succ_self _))
    apply (ih (fun k lt => enabled k (Nat.lt_trans lt (Nat.lt_succ_self _)))).snoc
    simpa [Nat.repeat,tick,h] using next_step h

/-- Iteration always has a legal prefix to its endpoint. After a halt the
    driver may tick again without adding an interaction to that prefix. -/
theorem repeat_prefix (o : Oracle) (n : Nat) (s : RefState) :
    ∃ k, Schedule.Steps (RefStep o) k s (Nat.repeat (tick o) n s) := by
  induction n with
  | zero => exact ⟨0,.nil⟩
  | succ n ih =>
    obtain ⟨k,pre⟩ := ih
    cases h : next o (Nat.repeat (tick o) n s) with
    | none => exact ⟨k,by simpa only [Nat.repeat,tick,h,Option.getD_none] using pre⟩
    | some u => exact ⟨k+1,by simpa only [Nat.repeat,tick,h,Option.getD_some] using pre.snoc (next_step h)⟩

end S8S10.ReferenceDriver
