import S8S10.PortOriginFirst
import S8S10.Problem

namespace S8S10.ReferenceDriver

open Schedule
open PortOrigin.First (moves mem_moves)

/-- One deterministic witness schedule. Its choice is used only in the
    proof of adequacy; native and physical scheduling remain unrestricted. -/
def next (o : Oracle) (r : RefState) : Option RefState := do
  let m ← (moves r.net).head?
  let rhs ← nativeRhs (o r m.i m.j) m.a m.b
  return ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs,
    frameOf o r m.i m.j m.a m.b :: r.past⟩

theorem next_step (found : next o r = some s) : RefStep o r s := by
  obtain ⟨m,first,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨rhs,choice,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨_,RefFire.fire ((mem_moves r.net m).mp (List.mem_of_mem_head? first)) choice⟩

theorem next_none : next o r = none ↔ Terminal (RefStep o) r := by
  constructor
  · intro stalled
    apply (ref_terminal_iff o r).mpr
    intro i j a b active
    have mem := (mem_moves r.net ⟨i,j,a,b⟩).mpr active
    cases first : moves r.net with
    | nil => simp [first] at mem
    | cons m ms =>
      have live := (mem_moves r.net m).mp (first ▸ List.mem_cons_self)
      have enabled := nativeRhs_total _ _ live.2.2.2.1 live.2.2.2.2.1 (o r m.i m.j)
      obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp enabled
      simp [next,first,rule] at stalled
  · intro stop
    cases found : next o r with
    | none => rfl
    | some s => exact False.elim (stop _ (next_step found))

/-- A successful run records a whole-net halt, including if the last
    available step used the last unit of fuel. -/
def finish? (o : Oracle) : Nat → RefState → Option RefState
  | 0,r => if (moves r.net).isEmpty then some r else none
  | k+1,r => match next o r with
    | none => some r
    | some s => finish? o k s

private theorem empty_iff (o : Oracle) (r : RefState) :
    (moves r.net).isEmpty = true ↔ Terminal (RefStep o) r := by
  rw [← next_none]
  cases first : moves r.net with
  | nil => simp [next,first]
  | cons m ms =>
    have live := (mem_moves r.net m).mp (first ▸ List.mem_cons_self)
    obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total _ _ live.2.2.2.1 live.2.2.2.2.1 (o r m.i m.j))
    simp [next,first,rule]

theorem sound (found : finish? o k r = some s) :
    (∃ n ≤ k, Steps (RefStep o) n r s) ∧ Terminal (RefStep o) s := by
  induction k generalizing r with
  | zero =>
    unfold finish? at found
    split at found <;> try contradiction
    cases found
    exact ⟨⟨0,Nat.le_refl _,.nil⟩,(empty_iff ..).mp ‹_›⟩
  | succ k ih =>
    unfold finish? at found
    split at found
    · cases found
      exact ⟨⟨0,Nat.zero_le _,.nil⟩,next_none.mp ‹_›⟩
    · obtain ⟨⟨n,bound,tail⟩,stop⟩ := ih found
      exact ⟨⟨n+1,by omega,.cons (next_step ‹_›) tail⟩,stop⟩

/-- Fuel exhaustion produces evidence of a strictly longer legal prefix. -/
theorem unfinished (out : finish? o k r = none) :
    ∃ s, Steps (RefStep o) (k+1) r s := by
  induction k generalizing r with
  | zero =>
    have live : ¬ Terminal (RefStep o) r := by
      intro stop
      simp [finish?,(empty_iff ..).mpr stop] at out
    cases h : next o r with
    | none => exact (live (next_none.mp h)).elim
    | some s => exact ⟨s,.cons (next_step h) .nil⟩
  | succ k ih =>
    unfold finish? at out
    split at out <;> try contradiction
    obtain ⟨s,tail⟩ := ih out
    exact ⟨s,.cons (next_step ‹_›) tail⟩

theorem finish_of_bound (bound : ∀ n u, Steps (RefStep o) n r u → n ≤ k) :
    ∃ s, finish? o k r = some s := by
  cases h : finish? o k r with
  | some s => exact ⟨s,rfl⟩
  | none =>
    obtain ⟨u,long⟩ := unfinished h
    have := bound _ _ long
    omega

end S8S10.ReferenceDriver
