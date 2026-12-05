import S8S10.NativeLamFanWord

/-! Pure structural closure of the marked-word grammar under insertion of
an ordinary reader event. No stack execution or final-head premise is used. -/
namespace S8S10.PortOrigin.NativeLamMarkedIdle

open NativeLamFanEvents (Event)
open NativeLamFanWord (depth Balanced Marked)

/-- Inserting idle anywhere preserves every prefix-depth scan. -/
private theorem depth_insert_idle (left right : List Event) (n : Nat) :
    depth (left ++ .idle :: right) n = depth (left ++ right) n := by
  induction left generalizing n with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | idle => exact ih n
    | push bit => exact ih (n+1)
    | pop =>
      cases n with
      | zero => rfl
      | succ n => exact ih n

/-- Balanced words remain balanced under an idle at any cut. -/
theorem balanced_insert_idle (safe : Balanced (left ++ right)) :
    Balanced (left ++ .idle :: right) := by
  change depth (left ++ .idle :: right) 0 = some 0
  rw [depth_insert_idle]
  exact safe

private theorem marked_insert_at (marked : Marked b word)
    (cut : word = left ++ right) : Marked b (left ++ .idle :: right) := by
  induction marked generalizing left right with
  | balanced safe =>
    exact .balanced (balanced_insert_idle (cut ▸ safe))
  | @append first second leftMarked rightMarked ihLeft ihRight =>
    rcases List.append_eq_append_iff.mp cut with ⟨middle,rfl,split⟩ | ⟨middle,split,rfl⟩
    · simpa only [List.append_assoc] using Marked.append leftMarked (ihRight split)
    · simpa only [List.append_assoc,List.cons_append] using Marked.append (ihLeft split) rightMarked
  | @restore inner safe =>
    cases left with
    | nil =>
      simp only [List.nil_append] at cut ⊢
      rw [← cut]
      exact Marked.idle (.restore safe)
    | cons event left =>
      simp only [List.cons_append,List.cons.injEq] at cut
      rcases cut with ⟨rfl,cut⟩
      rcases List.append_eq_append_iff.mp cut with ⟨middle,rfl,last⟩ | ⟨middle,inside,rfl⟩
      · rcases List.singleton_eq_append_iff.mp last with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · have inserted : Balanced (inner ++ [.idle]) :=
            balanced_insert_idle (left := inner) (right := []) (by simpa only [List.append_nil] using safe)
          have restored : Marked b (.pop :: ((inner ++ [.idle]) ++ [.push b])) := .restore inserted
          simpa only [List.append_nil,List.cons_append,List.append_assoc,List.singleton_append] using restored
        · have restored : Marked b (.pop :: (inner ++ [.push b])) := .restore safe
          have idle : Marked b [.idle] := .balanced (Balanced.idle Balanced.nil)
          simpa only [List.append_nil,List.cons_append,List.append_assoc] using Marked.append restored idle
      · have inserted : Balanced (left ++ .idle :: middle) := balanced_insert_idle (inside ▸ safe)
        have restored : Marked b (.pop :: ((left ++ .idle :: middle) ++ [.push b])) := .restore inserted
        simpa only [List.cons_append,List.append_assoc] using restored

/-- The original structural Marked grammar is closed under insertion of an
idle at any chosen position, including inside a restore interval. -/
theorem marked_insert_idle (marked : Marked b (left ++ right)) :
    Marked b (left ++ .idle :: right) := marked_insert_at marked rfl

/-- In particular a copied lambda's ordinary layer can precede a final
matching push without changing the structural marker certificate. -/
theorem marked_before_final_push (marked : Marked b (left ++ [.push b])) :
    Marked b (left ++ [.idle,.push b]) := marked_insert_idle marked

/-- A restoring marked word ending in push must have a nonempty prefix:
a lone push would add a bit instead of preserving the marker stack. -/
theorem marked_before_push_nonempty (marked : Marked b (word ++ [.push b])) : word ≠ [] := by
  intro empty
  subst word
  have impossible := marked.run []
  simp [NativeLamFanWord.run,NativeLamFanEvents.applyEvent] at impossible

end S8S10.PortOrigin.NativeLamMarkedIdle
