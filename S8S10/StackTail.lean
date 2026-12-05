import Init

namespace S8S10.PortOrigin.StackTail

/-- The finite prefix of the repetition of the nonempty word `b :: bs`.
Rotation retains the entire nonempty word. -/
def periodic : Nat → Bool → List Bool → List Bool
  | 0, _, _ => []
  | n+1, b, [] => b :: periodic n b []
  | n+1, b, c::cs => b :: periodic n c (cs ++ [b])

theorem fixed_prefix_iff (n : Nat) (b : Bool) (bs tail : List Bool) :
    tail.take n = ((b :: bs) ++ tail).take n ↔
      ∃ rest, tail = periodic n b bs ++ rest := by
  induction n generalizing b bs tail with
  | zero => simp [periodic]
  | succ n ih =>
    cases tail with
    | nil => cases bs <;> simp [periodic]
    | cons a tail =>
      change a :: tail.take n = b :: (bs ++ a :: tail).take n ↔ _
      by_cases h : a = b
      · subst a
        have rot : bs ++ b :: tail = (bs ++ [b]) ++ tail := by simp
        rw [rot]
        cases bs with
        | nil => simpa [periodic] using ih b [] tail
        | cons c cs => simpa [periodic] using ih c (cs ++ [b]) tail
      · cases bs <;> simp [periodic,h]

/-- `none` is incompatible. `some p` represents exactly the older
tails starting with `p`; the empty prefix admits all tails. -/
def require : Nat → List Bool → List Bool → Option (List Bool)
  | 0, _, _ => some []
  | _+1, [], [] => some []
  | n+1, [], b::bs => some (periodic (n+1) b bs)
  | n+1, b::bs, [] => some (periodic (n+1) b bs)
  | n+1, b::bs, c::cs => if b = c then require n bs cs else none

theorem require_spec (n : Nat) (u v tail : List Bool) :
    (u ++ tail).take n = (v ++ tail).take n ↔
      ∃ p rest, require n u v = some p ∧ tail = p ++ rest := by
  induction n generalizing u v with
  | zero => simp [require]
  | succ n ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [require]
      | cons c cs =>
        rw [List.nil_append,fixed_prefix_iff]
        constructor
        · rintro ⟨rest,eq⟩
          exact ⟨_,rest,rfl,eq⟩
        · rintro ⟨p,rest,h,eq⟩
          cases h
          exact ⟨rest,eq⟩
    | cons b bs =>
      cases v with
      | nil =>
        rw [List.nil_append,eq_comm,fixed_prefix_iff]
        constructor
        · rintro ⟨rest,eq⟩
          exact ⟨_,rest,rfl,eq⟩
        · rintro ⟨p,rest,h,eq⟩
          cases h
          exact ⟨rest,eq⟩
      | cons c cs =>
        by_cases h : b = c
        · subst c
          simpa [require] using ih bs cs
        · simp [require,h]

example : require 5 [] [false,true] = some [false,true,false,true,false] := rfl

end S8S10.PortOrigin.StackTail
