import S8S10.SourceWordLength
import S8S10.SourceSnapshotOrigins

namespace S8S10.PortOrigin.SourceSuffixWords

open SourceMarkWords (Word Free code words)
open Development (Mark Marked Image)
open FiniteSourceHistory (Reach initial step)
open Source (Addr)

/-- Two current occurrence words cannot be proper suffixes of one another. -/
def Separated (ws : List Word) : Prop :=
  ∀ ⦃x y⦄, x ∈ ws → y ∈ ws → x <:+ y → x = y

private def Mix (outside arg : List Word) (w : Word) : Prop :=
  w ∈ outside ∨ ∃ l ∈ outside, ∃ r ∈ arg, w = l ++ r

private theorem widen (inc : ∀ x ∈ a, x ∈ b) (h : Mix a r w) : Mix b r w := by
  rcases h with old | ⟨l,hl,q,hq,eq⟩
  · exact .inl (inc _ old)
  · exact .inr ⟨l,inc _ hl,q,hq,eq⟩

private theorem subst (b : Marked) (σ : Nat → Image) {arg : List Word}
    (images : ∀ k a, σ k = .actual a → ∀ w ∈ words a, w ∈ arg) :
    ∀ w ∈ words (b.subst σ), Mix (words b) arg w := by
  induction b generalizing σ with
  | var m k =>
    intro w hw
    cases h : σ k with
    | index => exact .inl (by simpa [Marked.subst,h,words] using hw)
    | actual a =>
      simp only [Marked.subst,h,SourceMarkWords.words_push,List.mem_map] at hw
      obtain ⟨r,hr,rfl⟩ := hw
      exact .inr ⟨_,List.mem_singleton_self _,r,images k a h r hr,rfl⟩
  | lam m b ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | child
    · exact .inl (.head _)
    · apply widen (fun x hx => List.mem_cons_of_mem (code m) hx) (ih _ ?_ _ child)
      intro k a h w hw
      cases k with
      | zero => contradiction
      | succ k =>
        cases e : σ k with
        | index => simp [Development.liftImage,e] at h
        | actual b =>
          cases (by simpa [Development.liftImage,e] using h : b.rename Nat.succ = a)
          exact images k b e _ (SourceMarkWords.words_rename .. ▸ hw)
  | app m f a ihf iha =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | child
    · exact .inl (.head _)
    · rcases List.mem_append.mp child with l | r
      · exact widen (fun x hx => .tail _ (List.mem_append_left _ hx)) (ihf _ images _ l)
      · exact widen (fun x hx => .tail _ (List.mem_append_right _ hx)) (iha _ images _ r)

/-- A single substitution cuts out one argument. All new words are
    surviving outside words or concatenations of a use and an argument word. -/
private def Cut (old new_ : List Word) : Prop :=
  ∃ pre arg post, old = pre ++ arg ++ post ∧ ∀ w ∈ new_, Mix (pre ++ post) arg w

private theorem frame (h : Cut old new_) (l r : List Word) :
    Cut (l ++ old ++ r) (l ++ new_ ++ r) := by
  obtain ⟨pre,arg,post,rfl,shape⟩ := h
  refine ⟨l ++ pre,arg,post ++ r,by simp [List.append_assoc],?_⟩
  intro w mem
  simp only [List.mem_append] at mem
  rcases mem with (hl | mid) | hr
  · exact .inl (by simp [hl])
  · exact widen (fun x hx => by simp only [List.mem_append] at hx ⊢; grind) (shape _ mid)
  · exact .inl (by simp [hr])

private theorem cut_of_step (fire : step s p = some u) : Cut (words s) (words u) := by
  induction p generalizing s u with
  | nil =>
    cases s with
    | var | lam => cases fire
    | app m f a => cases f with
      | var | app => cases fire
      | lam n b =>
        cases Option.some.inj fire
        refine ⟨code m :: code n :: words b,words a,[],by simp [words],?_⟩
        intro w hw
        apply widen (a := words b) (fun x hx => by simp [hx]) (subst b _ ?_ w hw)
        intro k v h
        cases k <;> cases h
        exact fun _ mem => mem
  | cons d p ih =>
    cases s with
    | var => cases d <;> cases fire
    | lam m b => cases d with
      | fn | arg => cases fire
      | body =>
        obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ fire)
        simpa [words] using frame (ih h) [code m] []
    | app m f a => cases d with
      | body => cases f <;> cases fire
      | fn =>
        obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ fire)
        simpa [words] using frame (ih h) [code m] (words a)
      | arg =>
        obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ fire)
        simpa [words] using frame (ih h) (code m :: words f) []

private theorem separated_step (cut : Cut old new_) (free : Free old)
    (sep : Separated old) : Separated new_ := by
  obtain ⟨pre,arg,post,rfl,shape⟩ := cut
  let out := pre ++ post
  have outside {w : Word} (hw : w ∈ out) : w ∈ pre ++ arg ++ post := by
    simp only [out,List.mem_append] at hw; simp only [List.mem_append]; grind
  have inside {w : Word} (hw : w ∈ arg) : w ∈ pre ++ arg ++ post := by simp [hw]
  have disjoint {w : Word} (a : w ∈ out) (b : w ∈ arg) : False := by
    obtain ⟨first,_,between⟩ := List.pairwise_append.mp free
    rcases List.mem_append.mp a with hp | hq
    · exact ((List.pairwise_append.mp first).2.2 w hp w b).1 (List.prefix_refl _)
    · exact (between w (List.mem_append_right _ b) w hq).1 (List.prefix_refl _)
  have ends {x y z : Word} (hx : x ∈ pre ++ arg ++ post) (hy : y ∈ pre ++ arg ++ post)
      (a : x <:+ z) (b : y <:+ z) : x = y :=
    (List.suffix_or_suffix_of_suffix a b).elim (sep hx hy) (fun e => (sep hy hx e).symm)
  intro x y hx hy suf
  rcases shape _ hx with left | ⟨l,hl,r,hr,rfl⟩ <;>
    rcases shape _ hy with right | ⟨k,hk,q,hq,rfl⟩
  · exact sep (outside left) (outside right) suf
  · exact (disjoint left ((ends (outside left) (inside hq) suf (List.suffix_append ..)).symm ▸ hq)).elim
  · have eq := sep (inside hr) (outside right) ((List.suffix_append ..).trans suf)
    exact (disjoint right (eq ▸ hr)).elim
  · have eq := ends (inside hr) (inside hq) ((List.suffix_append ..).trans suf) (List.suffix_append ..)
    subst q
    obtain ⟨p,joined⟩ := suf
    have small : p ++ l = k := List.append_cancel_right (bs := r) (by simpa [List.append_assoc] using joined)
    rw [sep (outside hl) (outside hk) ⟨p,small⟩]

theorem preserves (path : Reach s u) (free : Free (words s)) (sep : Separated (words s)) :
    Separated (words u) := by
  induction path with
  | refl => exact sep
  | cons fire _ ih =>
    exact ih ((SourceMarkWords.step_expansion fire free).free free) (separated_step (cut_of_step fire) free sep)

/-- No closedness, termination or strategy hypothesis. -/
theorem reachable (path : Reach (initial t) s) : Separated (words s) := by
  apply preserves path (SourceMarkWords.initial_free t)
  intro x y hx hy suf
  obtain ⟨_,m,_,rfl⟩ := SourceMarkWords.exists_read_of_mem hx
  apply suf.eq_of_length_le
  exact Nat.le_trans (SourceWordLength.start t _ hy) (by simp [code])

theorem address_mem (found : (SourceMarkWords.address? s w).isSome = true) : w ∈ words s := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp found
  have pass := List.find?_some (p := fun p => (RepeatedSource.markAt s p).map code == some w) h
  obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp pass)
  exact SourceMarkWords.word_mem read

/-- A word newly made by this beta ends in a word of this very argument.
    Retain the argument in the conclusion so that its old binders can
    later be located in the redex. -/
theorem factor_at {arg body : Marked} (fire : step s cut = some u)
    (atCut : RepeatedLocalHistory.subtree s cut = some (.app ap (.lam lm body) arg)) (hw : w ∈ words u) :
    w ∈ words s ∨ ∃ l ∈ words s, ∃ r ∈ words arg, w = l ++ r := by
  change Mix (words s) (words arg) w
  induction cut generalizing s u with
  | nil =>
    rw [RepeatedLocalHistory.subtree] at atCut
    cases Option.some.inj atCut
    cases Option.some.inj fire
    apply widen (a := words body) (fun x hx => by simp [words,hx]) (subst body _ ?_ w hw)
    intro k v h
    cases k <;> cases h
    exact fun _ mem => mem
  | cons d rest ih =>
    cases s with
    | var => cases d <;> cases fire
    | lam m b => cases d with
      | fn | arg => cases fire
      | body =>
        obtain ⟨z,edge,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ fire)
        rcases List.mem_cons.mp hw with rfl | h
        · exact .inl (.head _)
        · exact widen (fun _ e => .tail _ e) (ih edge atCut h)
    | app m f a => cases d with
      | body => cases f <;> cases fire
      | fn =>
        obtain ⟨z,edge,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ fire)
        rcases List.mem_cons.mp hw with rfl | h
        · exact .inl (.head _)
        · rcases List.mem_append.mp h with sub | old
          · exact widen (fun _ e => .tail _ (List.mem_append_left _ e)) (ih edge atCut sub)
          · exact .inl (.tail _ (List.mem_append_right _ old))
      | arg =>
        obtain ⟨z,edge,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ fire)
        rcases List.mem_cons.mp hw with rfl | h
        · exact .inl (.head _)
        · rcases List.mem_append.mp h with old | sub
          · exact .inl (.tail _ (List.mem_append_left _ old))
          · exact widen (fun _ e => .tail _ (List.mem_append_right _ e)) (ih edge atCut sub)

end S8S10.PortOrigin.SourceSuffixWords
