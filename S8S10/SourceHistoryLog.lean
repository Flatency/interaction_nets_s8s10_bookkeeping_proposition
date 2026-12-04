import S8S10.FiniteSourceHistory

namespace S8S10.PortOrigin.FiniteSourceHistory
open Development (Marked)
open Source (Addr)

/-- Replay current-term β addresses. Only successful steps can emit an entry.
    The observation receives the actual pre- and post-step terms and may keep
    just a fragment of either. A successful replay can have an empty log. -/
def log (emit : Marked → Addr → Marked → Option α) (s : Marked) :
    List Addr → Option (List α)
  | [] => some []
  | p :: rest => do
    let u ← step s p
    let tail ← log emit u rest
    return (emit s p u).toList ++ tail

theorem log_legal {emit : Marked → Addr → Marked → Option α} (moves : List Addr) (s : Marked) :
    (log emit s moves).isSome = (run s moves).isSome := by
  induction moves generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [log, run, hs]
    | some u =>
      have h := ih u
      cases hlog : log emit u ps <;> simpa [log, run, hs, hlog] using h

/-- Every retained observation comes from a legal event of the address list.
    The factorization includes the rest of the run, even when it later erases
    the observed subterm. Conversely, each matching event is retained. -/
theorem mem_log_iff {emit : Marked → Addr → Marked → Option α}
    (ok : log emit s moves = some saved) :
    item ∈ saved ↔ ∃ before p after t u, moves = before ++ p :: after ∧
      run s before = some t ∧ step t p = some u ∧ emit t p u = some item := by
  induction moves generalizing s saved with
  | nil =>
    cases ok
    constructor
    · intro h; contradiction
    · rintro ⟨before,p,after,_,_,eq,_⟩
      cases before <;> contradiction
  | cons a rest ih =>
    cases hs : step s a with
    | none => simp [log, hs] at ok
    | some u =>
      cases ht : log emit u rest with
      | none => simp [log, hs, ht] at ok
      | some tail =>
        simp [log, hs, ht] at ok
        subst saved
        rw [List.mem_append, Option.mem_toList]
        constructor
        · rintro (here | later)
          · exact ⟨[],a,rest,s,u,rfl,rfl,hs,here⟩
          · obtain ⟨front,p,back,t,v,eq,hr,hv,em⟩ := (ih ht).mp later
            exact ⟨a :: front,p,back,t,v,by simp [eq],by simpa [run,hs] using hr,hv,em⟩
        · rintro ⟨front,p,back,t,v,eq,hr,hv,em⟩
          cases front with
          | nil =>
            obtain ⟨rfl,rfl⟩ := List.cons.inj eq
            cases hr
            cases hs.symm.trans hv
            exact .inl em
          | cons h front =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj eq
            exact .inr ((ih ht).mpr ⟨front,p,back,t,v,rfl,by simpa [run,hs] using hr,hv,em⟩)

end S8S10.PortOrigin.FiniteSourceHistory
