import S8S10.SourceHistoryLog

namespace S8S10.PortOrigin.FiniteSourceHistory

open Development (Marked)
open Source (Addr)

theorem run_append (s : Marked) (xs ys : List Addr) :
    run s (xs ++ ys) = (run s xs).bind (fun u => run u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => cases h : step s p <;> simp [run,h,ih]

variable {emit : Marked → Addr → Marked → Option α}

theorem log_append (pre : run s xs = some u) (before : log emit s xs = some a) :
    log emit s (xs ++ ys) = (log emit u ys).map (a ++ ·) := by
  induction xs generalizing s a with
  | nil => cases pre; cases before; simp
  | cons p ps ih =>
    obtain ⟨v,fire,tail⟩ := Option.bind_eq_some_iff.mp pre
    cases saved : log emit v ps with
    | none => simp [log,fire,saved] at before
    | some obs =>
      simp [log,fire,saved] at before
      subst a
      cases last : log emit u ys <;> simp [log,fire,ih tail saved,last,List.append_assoc]

theorem log_append_of_run (pre : run s xs = some u) (suffix : run u ys = some v)
    (before : log emit s xs = some a) :
    ∃ b, log emit u ys = some b ∧ log emit s (xs ++ ys) = some (a ++ b) := by
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp ((log_legal (emit := emit) ys u).trans (by simp [suffix]))
  exact ⟨b,h,by simp [log_append pre before,h]⟩

/-- The outer option validates the entire script, including its tail after
    a successful observation. The inner option records the first emission. -/
def firstEvent (emit : Marked → Addr → Marked → Option α) (s : Marked) (xs : List Addr) :=
  (log emit s xs).map List.head?

theorem firstEvent_append (pre : run s xs = some u) (before : firstEvent emit s xs = some seen) :
    firstEvent emit s (xs ++ ys) = (firstEvent emit u ys).map (fun late => seen <|> late) := by
  obtain ⟨as,read,eq⟩ := Option.map_eq_some_iff.mp before
  subst seen
  simp only [firstEvent,log_append pre read,Option.map_map]
  cases log emit u ys <;> cases as <;> rfl

theorem firstEvent_kept (pre : run s xs = some u) (suffix : run u ys = some v)
    (before : firstEvent emit s xs = some (some item)) :
    firstEvent emit s (xs ++ ys) = some (some item) := by
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp ((log_legal (emit := emit) ys u).trans (by simp [suffix]))
  rw [firstEvent_append pre before]
  simp [firstEvent,h]

/-- Filtering an emitted event immediately has exactly the same first hit
    as projecting the retained events afterwards. -/
theorem firstEvent_project (emit : Marked → Addr → Marked → Option α) (f : α → Option β)
    (s : Marked) (xs : List Addr) :
    firstEvent (fun t p u => (emit t p u).bind f) s xs =
      (log emit s xs).map (List.findSome? f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases fire : step s p with
    | none => simp [firstEvent,log,fire]
    | some u =>
      have h := ih u
      unfold firstEvent at *
      cases old : log emit u ps <;>
        cases new : log (fun t p v => (emit t p v).bind f) u ps <;>
        simp [old,new] at h <;>
        cases e : emit s p u <;> simp [log,fire,old,new,e,h] <;>
        rename_i a <;> cases hit : f a <;> simp [hit,List.findSome?]

end S8S10.PortOrigin.FiniteSourceHistory
