import S8S10.SourceMarkWords
import S8S10.FiniteSourceHistory

namespace S8S10.PortOrigin.SourceMarkWords

open Source (Addr)
open Development (Marked Mark Image)

/-- Each old occurrence contributes a (possibly empty) consecutive block
    of descendants. Every entry in that block extends the old word. -/
inductive Expansion : List (List Addr) → List (List Addr) → Prop
  | nil : Expansion [] []
  | cons {x block xs ys} : Free block → (∀ y ∈ block, x <+: y) → Expansion xs ys →
      Expansion (x :: xs) (block ++ ys)

theorem Expansion.ancestor (e : Expansion xs ys) {w} (mem : w ∈ ys) :
    ∃ v ∈ xs, v <+: w := by
  induction e with
  | nil => cases mem
  | cons _ pref _ ih =>
    rcases List.mem_append.mp mem with a | b
    · exact ⟨_,.head _,pref _ a⟩
    · obtain ⟨v,h,p⟩ := ih b
      exact ⟨v,.tail _ h,p⟩

private theorem Independent.descendants (h : Independent x y) (left : x <+: a) (right : y <+: b) :
    Independent a b :=
  ⟨fun p => (List.prefix_or_prefix_of_prefix (left.trans p) right).elim h.1 h.2,
    fun p => (List.prefix_or_prefix_of_prefix left (right.trans p)).elim h.1 h.2⟩

theorem Expansion.free (e : Expansion xs ys) (initial : Free xs) : Free ys := by
  induction e with
  | nil => exact .nil
  | cons block pref tail ih =>
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp initial
    apply List.pairwise_append.mpr
    refine ⟨block,ih rest,?_⟩
    intro a ha b hb
    obtain ⟨y,member,origin⟩ := tail.ancestor hb
    exact (apart y member).descendants (pref _ ha) origin

private theorem Expansion.keep (e : Expansion xs ys) (w : List Addr) : Expansion (w :: xs) (w :: ys) :=
  .cons (block := [w]) (by simp [Free]) (by simp) e

private theorem Expansion.append (one : Expansion xs ys) (two : Expansion us vs) :
    Expansion (xs ++ us) (ys ++ vs) := by
  induction one with
  | nil => exact two
  | cons free pref _ ih => simpa only [List.cons_append,List.append_assoc] using Expansion.cons free pref ih

private theorem Expansion.same (xs : List (List Addr)) : Expansion xs xs := by
  induction xs with
  | nil => exact .nil
  | cons w _ ih => exact ih.keep w

private theorem Expansion.drop (xs : List (List Addr)) : Expansion xs [] := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (block := []) .nil (by simp) ih

theorem words_rename (t : Marked) (ρ : Nat → Nat) : words (t.rename ρ) = words t := by
  induction t generalizing ρ <;> simp_all [Marked.rename,words]

theorem words_push (t : Marked) (xs : List Addr) :
    words (t.push xs) = (words t).map (xs ++ ·) := by
  have head (m : Mark) : code ⟨m.origin,xs ++ m.copies⟩ = xs ++ code m := List.append_assoc ..
  induction t with
  | var m k => exact congrArg (fun w => [w]) (head m)
  | lam m b ih => exact congr (congrArg List.cons (head m)) ih
  | app m f a ihf iha =>
    simpa only [words,List.map_cons,List.map_append] using
      congr (congrArg List.cons (head m)) (congr (congrArg List.append ihf) iha)

private theorem free_prefixed (h : Free xs) (base : List Addr) : Free (xs.map (base ++ ·)) := by
  apply List.pairwise_map.mpr
  simpa [Independent] using h

private def GoodImages (σ : Nat → Image) := ∀ k t, σ k = .actual t → Free (words t)

private theorem GoodImages.lift (good : GoodImages σ) : GoodImages (Development.liftImage σ) := by
  intro k t hit
  cases k with
  | zero => contradiction
  | succ k =>
    cases h : σ k with
    | index => simp [Development.liftImage,h] at hit
    | actual a =>
      obtain rfl : a.rename Nat.succ = t := by simpa [Development.liftImage,h] using hit
      rw [words_rename]
      exact good k a h

private theorem subst_expansion (b : Marked) (σ : Nat → Image) (good : GoodImages σ) :
    Expansion (words b) (words (b.subst σ)) := by
  induction b generalizing σ with
  | var m k =>
    cases h : σ k with
    | index => simpa [Marked.subst,h,words] using Expansion.same [code m]
    | actual a =>
      rw [Marked.subst,h,words_push]
      have pref : ∀ z ∈ (words a).map (code m ++ ·), code m <+: z := by
        intro z mem
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
        exact List.prefix_append ..
      simpa only [words,List.append_nil,code] using
        Expansion.cons (free_prefixed (good k a h) (code m)) pref Expansion.nil
  | lam m b ih => exact (ih _ good.lift).keep _
  | app m f a ihf iha => exact ((ihf _ good).append (iha _ good)).keep _

theorem step_expansion (step : FiniteSourceHistory.step s cut = some u) (initial : Free (words s)) :
    Expansion (words s) (words u) := by
  induction cut generalizing s u with
  | nil =>
    cases s with
    | var => cases step
    | lam => cases step
    | app appMark f a =>
      cases f with
      | var => cases step
      | app => cases step
      | lam lamMark b =>
        obtain rfl : Development.inst b a = u := Option.some.inj step
        have arg := (List.pairwise_append.mp (List.pairwise_cons.mp initial).2).2.1
        have good : GoodImages (fun | 0 => .actual a | n+1 => .index n) := by
          intro k t eq
          cases k with
          | zero => cases eq; exact arg
          | succ => contradiction
        have body := (subst_expansion b _ good).append (Expansion.drop (words a))
        have header := Expansion.drop [code appMark,code lamMark]
        simpa [words,Development.inst] using header.append body
  | cons d cut ih =>
    cases s with
    | var => cases d <;> cases step
    | lam m b =>
      cases d with
      | fn | arg => cases step
      | body =>
        obtain ⟨v,sub,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ step)
        exact (ih sub (List.pairwise_cons.mp initial).2).keep _
    | app m f a =>
      obtain ⟨freeF,freeA,_⟩ := List.pairwise_append.mp (List.pairwise_cons.mp initial).2
      cases d with
      | body => cases f <;> cases step
      | fn =>
        obtain ⟨v,sub,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ step)
        exact ((ih sub freeF).append (Expansion.same _)).keep _
      | arg =>
        obtain ⟨v,sub,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ step)
        exact ((Expansion.same _).append (ih sub freeA)).keep _

theorem preserves (path : FiniteSourceHistory.Reach s u) (initial : Free (words s)) : Free (words u) := by
  induction path with
  | refl => exact initial
  | cons step _ ih => exact ih ((step_expansion step initial).free initial)

end S8S10.PortOrigin.SourceMarkWords
