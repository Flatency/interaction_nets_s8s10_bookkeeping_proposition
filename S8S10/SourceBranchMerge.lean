import S8S10.SourceEventExchange

namespace S8S10.PortOrigin.SourceBranchMerge

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (step run log)
open SourceDisjointHistory (Apart step_exchange step_subtree)
open SourceEventExchange (event)

/-- Only addresses from different scripts must be disjoint. -/
def CrossApart (xs ys : List Addr) : Prop := ∀ p ∈ xs, ∀ q ∈ ys, Apart p q

/-- A merge preserving the order and multiplicity of both input lists. -/
inductive Interleave : List α → List α → List α → Prop where
  | nil : Interleave [] [] []
  | left (x : α) (rest : Interleave xs ys zs) : Interleave (x :: xs) ys (x :: zs)
  | right (y : α) (rest : Interleave xs ys zs) : Interleave xs (y :: ys) (y :: zs)

theorem Interleave.append (xs ys : List α) : Interleave xs ys (xs ++ ys) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact .nil
    | cons y _ ih => exact .right y ih
  | cons x _ ih => exact .left x ih

theorem Interleave.perm (h : Interleave xs ys zs) : (xs ++ ys).Perm zs := by
  induction h with
  | nil => exact .nil
  | left x _ ih => exact ih.cons x
  | right y _ ih => exact List.perm_middle.trans (ih.cons y)

theorem Interleave.sublists (h : Interleave xs ys zs) : xs.Sublist zs ∧ ys.Sublist zs := by
  induction h with
  | nil => exact ⟨.slnil,.slnil⟩
  | left x _ ih => exact ⟨.cons₂ x ih.1,.cons x ih.2⟩
  | right y _ ih => exact ⟨.cons y ih.1,.cons₂ y ih.2⟩

variable {read : Addr → Marked → Marked → Option α}

private theorem logged (legal : run s xs = some t) : ∃ ls, log (event read) s xs = some ls :=
  Option.isSome_iff_exists.mp ((FiniteSourceHistory.log_legal xs s).trans (by simp [legal]))

/-- Replay a branch after a single independent step. The branch reads exactly
    the same local marked subtrees, including the contracta. -/
private theorem transport (apart : ∀ p ∈ xs, Apart p cut) (fire : step s cut = some b)
    (legal : run s xs = some t) (saved : log (event read) s xs = some ls) :
    ∃ v, run b xs = some v ∧ step t cut = some v ∧ log (event read) b xs = some ls := by
  induction xs generalizing s b ls with
  | nil => cases legal; cases saved; exact ⟨_,rfl,fire,rfl⟩
  | cons p ps ih =>
    obtain ⟨u,early,tail⟩ := Option.bind_eq_some_iff.mp legal
    obtain ⟨us,record⟩ := logged (read := read) tail
    obtain ⟨u',cross,late⟩ := step_exchange (apart p (.head _)) early fire
    obtain ⟨v,replay,last,kept⟩ := ih (fun q h => apart q (.tail _ h)) cross tail record
    have rev : Apart cut p := ⟨(apart p (.head _)).2,(apart p (.head _)).1⟩
    have same : event read b p u' = event read s p u := by
      simp only [event,step_subtree rev fire,step_subtree rev cross]
    simp [log,early,record] at saved
    exact ⟨v,by simp [run,late,replay],last,by simp [log,late,kept,same,saved]⟩

/-- The two outside edges of the square and the interleaved execution meet at
    one marked term. Every logged event keeps its order in its own branch. -/
theorem replay (order : Interleave xs ys zs) (apart : CrossApart xs ys)
    (left : run s xs = some a) (right : run s ys = some b)
    (ls : log (event read) s xs = some as) (rs : log (event read) s ys = some bs) :
    ∃ t cs, run a ys = some t ∧ run b xs = some t ∧ run s zs = some t ∧
      log (event read) s zs = some cs ∧ Interleave as bs cs := by
  induction order generalizing s a b as bs with
  | nil => cases left; cases right; cases ls; cases rs; exact ⟨_,[],rfl,rfl,rfl,rfl,.nil⟩
  | left p _ ih =>
    obtain ⟨u,fire,tail⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨us,record⟩ := logged (read := read) tail
    obtain ⟨v,moved,late,kept⟩ := transport
      (fun q h => ⟨(apart p (.head _) q h).2,(apart p (.head _) q h).1⟩) fire right rs
    obtain ⟨t,cs,fromA,fromV,merged,full,shuffle⟩ := ih
      (fun x hx => apart x (.tail _ hx)) tail moved record kept
    simp [log,fire,record] at ls
    subst as
    refine ⟨t,(event read s p u).toList ++ cs,fromA,by simp [run,late,fromV],
      by simp [run,fire,merged],by simp [log,fire,full],?_⟩
    cases event read s p u with
    | none => exact shuffle
    | some x => exact .left x shuffle
  | right q _ ih =>
    obtain ⟨u,fire,tail⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨us,record⟩ := logged (read := read) tail
    obtain ⟨v,moved,late,kept⟩ := transport (fun p h => apart p h q (.head _)) fire left ls
    obtain ⟨t,cs,fromV,fromB,merged,full,shuffle⟩ := ih
      (fun x hx y hy => apart x hx y (.tail _ hy)) moved tail kept record
    simp [log,fire,record] at rs
    subst bs
    refine ⟨t,(event read s q u).toList ++ cs,by simp [run,late,fromV],fromB,
      by simp [run,fire,merged],by simp [log,fire,full],?_⟩
    cases event read s q u with
    | none => exact shuffle
    | some y => exact .right y shuffle

/-- Legality of the two original branches suffices. The endpoint is chosen
    before the interleaving, and every interleaving logs the same multiset. -/
theorem merge (read : Addr → Marked → Marked → Option α) (apart : CrossApart xs ys)
    (left : run s xs = some a) (right : run s ys = some b) :
    ∃ t as bs, log (event read) s xs = some as ∧ log (event read) s ys = some bs ∧
      run a ys = some t ∧ run b xs = some t ∧ ∀ {zs}, Interleave xs ys zs →
        run s zs = some t ∧ ∃ cs, log (event read) s zs = some cs ∧ (as ++ bs).Perm cs := by
  obtain ⟨as,ls⟩ := logged (read := read) left
  obtain ⟨bs,rs⟩ := logged (read := read) right
  obtain ⟨t,_,fromA,fromB,_⟩ := replay (Interleave.append xs ys) apart left right ls rs
  refine ⟨t,as,bs,ls,rs,fromA,fromB,?_⟩
  intro zs order
  obtain ⟨v,cs,other,_,path,saved,shuffle⟩ := replay order apart left right ls rs
  cases Option.some.inj (fromA.symm.trans other)
  exact ⟨path,cs,saved,shuffle.perm⟩

/-- Prescribed subsequences from both original logs survive together, with
    repeated observations retained at distinct positions in their branch. -/
theorem merge_observations (order : Interleave xs ys zs) (apart : CrossApart xs ys)
    (left : run s xs = some a) (right : run s ys = some b)
    (ls : log (event read) s xs = some as) (rs : log (event read) s ys = some bs)
    (wantLeft : List.Sublist wantedLeft as) (wantRight : List.Sublist wantedRight bs) :
    ∃ t cs, run s zs = some t ∧ log (event read) s zs = some cs ∧
      Interleave as bs cs ∧ wantedLeft.Sublist cs ∧ wantedRight.Sublist cs := by
  obtain ⟨t,cs,_,_,path,saved,h⟩ := replay order apart left right ls rs
  exact ⟨t,cs,path,saved,h,wantLeft.trans h.sublists.1,wantRight.trans h.sublists.2⟩

end S8S10.PortOrigin.SourceBranchMerge
