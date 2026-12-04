import S8S10.SourceMarkExpansion

namespace S8S10.PortOrigin.SourceMarkWords

open Source (Addr)
open Development (Marked Mark Image)
abbrev Word := List Addr

private def AllWords (P : Word → Prop) (s : Marked) := ∀ w ∈ words s, P w

private theorem all_lam : AllWords P (.lam m s) ↔ P (code m) ∧ AllWords P s := by
  simp [AllWords,words]

private theorem all_app : AllWords P (.app m f a) ↔ P (code m) ∧ AllWords P f ∧ AllWords P a := by
  simp [AllWords,words,or_imp,forall_and]

private theorem subst_all (mul : ∀ x y, P x → P y → P (x ++ y))
    (body : AllWords P b) (args : ∀ k t, σ k = .actual t → AllWords P t) : AllWords P (b.subst σ) := by
  induction b generalizing σ with
  | var m k =>
    have one := body (code m) (.head _)
    cases h : σ k with
    | index j => simpa [AllWords,Marked.subst,h,words] using one
    | actual a =>
      intro w mem
      rw [Marked.subst,h,words_push] at mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      exact mul _ _ one (args k a h _ hx)
  | lam m b ih =>
    refine all_lam.mpr ⟨(all_lam.mp body).1,ih (all_lam.mp body).2 ?_⟩
    intro i t hit
    cases i with
    | zero => contradiction
    | succ i =>
      cases h : σ i with
      | index => simp [Development.liftImage,h] at hit
      | actual a =>
        obtain rfl : a.rename Nat.succ = t := by simpa [Development.liftImage,h] using hit
        simpa only [AllWords,words_rename] using args i _ h
  | app m f a ihf iha =>
    obtain ⟨head,hf,ha⟩ := all_app.mp body
    exact all_app.mpr ⟨head,ihf hf args,iha ha args⟩

private theorem step_all (mul : ∀ x y, P x → P y → P (x ++ y))
    (step : FiniteSourceHistory.step s p = some u) (h : AllWords P s) : AllWords P u := by
  induction p generalizing s u with
  | nil =>
    cases s with
    | var => cases step
    | lam => cases step
    | app m f a =>
      cases f with
      | var => cases step
      | app => cases step
      | lam n b =>
        obtain rfl : Development.inst b a = u := Option.some.inj step
        obtain ⟨_,fn,arg⟩ := all_app.mp h
        apply subst_all mul (all_lam.mp fn).2
        intro k t eq
        cases k with
        | zero => cases eq; exact arg
        | succ => contradiction
  | cons d p ih =>
    cases s with
    | var => cases d <;> cases step
    | lam m b =>
      cases d with
      | fn | arg => cases step
      | body =>
        obtain ⟨v,sub,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ step)
        exact all_lam.mpr ⟨(all_lam.mp h).1,ih sub (all_lam.mp h).2⟩
    | app m f a =>
      obtain ⟨head,hf,ha⟩ := all_app.mp h
      cases d with
      | body => cases f <;> cases step
      | fn =>
        obtain ⟨v,sub,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ step)
        exact all_app.mpr ⟨head,ih sub hf,ha⟩
      | arg =>
        obtain ⟨v,sub,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ step)
        exact all_app.mpr ⟨head,hf,ih sub ha⟩

/-- Any later word is a concatenation of whole words from the earlier
    snapshot. Erasure and reductions underneath lambdas are included. -/
theorem factors (run : FiniteSourceHistory.Reach s u) (mem : w ∈ words u) :
    ∃ xs : List Word, xs ≠ [] ∧ (∀ x ∈ xs, x ∈ words s) ∧ xs.flatten = w := by
  let P := fun v => ∃ xs : List Word, xs ≠ [] ∧ (∀ x ∈ xs, x ∈ words s) ∧ xs.flatten = v
  have mul (a b : Word) (left : P a) (right : P b) : P (a ++ b) := by
    obtain ⟨xs,nx,mx,rfl⟩ := left
    obtain ⟨ys,_,my,rfl⟩ := right
    exact ⟨xs ++ ys,by simp [nx],fun x h => (List.mem_append.mp h).elim (mx x) (my x),List.flatten_append ..⟩
  have start : AllWords P s := fun v hv => ⟨[v],by simp,by simpa using hv,by simp⟩
  have go {a b} (tr : FiniteSourceHistory.Reach a b) (ok : AllWords P a) : AllWords P b := by
    induction tr with
    | refl => exact ok
    | cons e _ ih => exact ih (step_all mul e ok)
  exact go run start _ mem

theorem words_nonempty (s : Marked) : ∀ x ∈ words s, x ≠ [] := by
  induction s with
  | var => simp [words,code]
  | lam _ _ ih => simpa [words,code] using ih
  | app m f a hf ha => simpa [words,code,or_imp,forall_and] using And.intro hf ha

theorem comparable_eq (free : Free xs) (xmem : x ∈ xs) (ymem : y ∈ xs) (pref : x <+: y) : x = y := by
  induction xs with
  | nil => cases xmem
  | cons head tail ih =>
    obtain ⟨sep,rest⟩ := List.pairwise_cons.mp free
    rcases List.mem_cons.mp xmem with rfl | hx <;> rcases List.mem_cons.mp ymem with rfl | hy
    · rfl
    · exact ((sep _ hy).1 pref).elim
    · exact ((sep _ hx).2 pref).elim
    · exact ih rest hx hy

theorem prefix_unique (free : Free xs) (xmem : x ∈ xs) (ymem : y ∈ xs)
    (a : x <+: w) (b : y <+: w) : x = y :=
  (List.prefix_or_prefix_of_prefix a b).elim (comparable_eq free xmem ymem)
    (fun h => (comparable_eq free ymem xmem h).symm)

/-- Decode against a snapshot, consuming one complete earlier word each
    time. The length bound also makes the function total on invalid inputs. -/
private def readWords (alphabet : List Word) : Nat → Word → Option (List Word)
  | _,[] => some []
  | 0,_ :: _ => none
  | fuel+1,w@(_ :: _) => do
    let x ← alphabet.find? (fun a => a.isPrefixOf w)
    return x :: (← readWords alphabet fuel (w.drop x.length))

def decode (s : Marked) (w : Word) := readWords (words s) w.length w

private theorem read_flatten (free : Free (words s)) (allowed : ∀ x ∈ xs, x ∈ words s)
    (bound : xs.length ≤ fuel) : readWords (words s) fuel xs.flatten = some xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases fuel with
    | zero => simp at bound
    | succ fuel =>
      have member := allowed x (.head _)
      have suffix := ih (fun y hy => allowed y (.tail _ hy)) (Nat.le_of_succ_le_succ bound)
      obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil (words_nonempty s _ member)
      let x := a :: as
      have hits : ((words s).find? (fun v => v.isPrefixOf (x ++ xs.flatten))) = some x := by
        have exists_ : ((words s).find? (fun v => v.isPrefixOf (x ++ xs.flatten))).isSome :=
          List.find?_isSome.mpr ⟨x,member,by simp⟩
        obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp exists_
        have hit : z.isPrefixOf (x ++ xs.flatten) = true :=
          List.find?_some (p := fun v : Word => v.isPrefixOf (x ++ xs.flatten)) hz
        exact hz.trans (congrArg some (prefix_unique free (List.mem_of_find?_eq_some hz) member
          (List.isPrefixOf_iff_prefix.mp hit) (List.prefix_append ..)))
      change ((words s).find? (fun v => v.isPrefixOf (x ++ xs.flatten))).bind _ = _
      rw [hits]
      simp [x,suffix]

theorem decode_flatten (free : Free (words s)) (allowed : ∀ x ∈ xs, x ∈ words s) :
    decode s xs.flatten = some xs := by
  apply read_flatten free allowed
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := words_nonempty s _ (allowed x (.head _))
    have h := ih (fun y hy => allowed y (.tail _ hy))
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    have := List.length_pos_iff.mpr hx
    omega

private theorem refine_list {xs : List Word} (free : Free (words s)) (run : FiniteSourceHistory.Reach s mid)
    (allowed : ∀ x ∈ xs, x ∈ words mid) :
    ∃ blocks, xs.mapM (decode s) = some blocks ∧
      (∀ x ∈ blocks.flatten, x ∈ words s) ∧ blocks.flatten.flatten = xs.flatten := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨front,_,members,joined⟩ := factors run (allowed x (.head _))
    obtain ⟨rest,read,eligible,flat⟩ := ih (fun y m => allowed y (.tail _ m))
    have first : decode s x = some front := joined ▸ decode_flatten free members
    exact ⟨front :: rest,by simp [List.mapM_cons,first,read],
      fun _ h => (List.mem_append.mp h).elim (members _) (eligible _),
      by simp [List.flatten_append,joined,flat]⟩

/-- Reading through an intermediate source snapshot gives exactly the
    same ordered word factors as reading the earliest snapshot directly. -/
theorem decode_through (free : Free (words s)) (early : FiniteSourceHistory.Reach s mid)
    (later : FiniteSourceHistory.Reach mid u) (mem : w ∈ words u) :
    decode s w = (do
      let xs ← decode mid w
      let rows ← xs.mapM (decode s)
      return rows.flatten) := by
  obtain ⟨xs,_,members,rfl⟩ := factors later mem
  obtain ⟨rows,read,eligible,flat⟩ := refine_list free early members
  rw [decode_flatten (preserves early free) members]
  change decode s xs.flatten = (xs.mapM (decode s)).bind _
  rw [read,← flat,decode_flatten free eligible]
  rfl

end S8S10.PortOrigin.SourceMarkWords
