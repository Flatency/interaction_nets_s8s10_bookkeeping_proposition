import S8S10.FiniteSourceHistory

namespace S8S10.PortOrigin.MarkedArgumentResiduals
open Development (Mark Marked Image liftImage inst)
open Source (Addr)
open FiniteSourceHistory (step run)

/-- Original node identity and membership in its copy history. The
raw lists can differ in multiplicity or order. -/
def SameMark (m n : Mark) : Prop :=
  m.origin = n.origin ∧ ∀ p, p ∈ m.copies ↔ p ∈ n.copies

inductive Same : Marked → Marked → Prop where
  | var : SameMark m n → Same (.var m k) (.var n k)
  | lam : SameMark m n → Same b c → Same (.lam m b) (.lam n c)
  | app : SameMark m n → Same f g → Same a b → Same (.app m f a) (.app n g b)

theorem SameMark.refl (m : Mark) : SameMark m m := ⟨rfl, fun _ => Iff.rfl⟩

theorem Same.refl (t : Marked) : Same t t := by
  induction t <;> constructor <;> first | exact SameMark.refl _ | assumption

theorem Same.trans (h : Same a b) (j : Same b c) : Same a c := by
  have glue {x y z} (l : SameMark x y) (r : SameMark y z) : SameMark x z :=
    ⟨l.1.trans r.1, fun p => (l.2 p).trans (r.2 p)⟩
  induction h generalizing c with
  | var m => cases j with | var n => exact .var (glue m n)
  | lam m _ ih => cases j with | lam n h => exact .lam (glue m n) (ih h)
  | app m _ _ ihf iha => cases j with | app n hf ha => exact .app (glue m n) (ihf hf) (iha ha)

theorem Same.symm (h : Same a b) : Same b a := by
  have reverse {m n : Mark} (h : SameMark m n) : SameMark n m :=
    ⟨h.1.symm,fun p => (h.2 p).symm⟩
  induction h with
  | var h => exact .var (reverse h)
  | lam h _ ih => exact .lam (reverse h) ih
  | app h _ _ hf ha => exact .app (reverse h) hf ha

theorem Same.erase_eq (h : Same a b) : a.erase = b.erase := by
  induction h <;> simp_all [Marked.erase]

theorem Same.markAt (h : Same a b) (p : Addr) :
    Option.Rel SameMark (RepeatedSource.markAt a p) (RepeatedSource.markAt b p) := by
  induction h generalizing p with
  | var m => cases p <;> first | exact .some m | exact .none
  | lam m _ ih =>
    cases p with
    | nil => exact .some m
    | cons d p => cases d <;> first | exact ih p | exact .none
  | app m _ _ hf ha =>
    cases p with
    | nil => exact .some m
    | cons d p => cases d <;> first | exact hf p | exact ha p | exact .none

theorem Same.rename (h : Same a b) (ρ : Nat → Nat) : Same (a.rename ρ) (b.rename ρ) := by
  induction h generalizing ρ <;> constructor <;> first | assumption | apply_assumption

private def prepend (w : List Addr) (m : Mark) : Mark := ⟨m.origin,w ++ m.copies⟩

private theorem push_congr (h : Same a b) {l r : List Addr}
    (same : ∀ p, p ∈ l ↔ p ∈ r) : Same (a.push l) (b.push r) := by
  have mark {m n} (h : SameMark m n) : SameMark (prepend l m) (prepend r n) :=
    ⟨h.1, fun p => by simpa only [prepend,List.mem_append] using or_congr (same p) (h.2 p)⟩
  induction h <;> constructor <;> first | exact mark (by assumption) | assumption

private theorem push_comp (t : Marked) (l r : List Addr) :
    (t.push r).push l = t.push (l ++ r) := by
  induction t <;> simp_all [Marked.push] <;>
    change prepend l (prepend r _) = prepend (l ++ r) _ <;>
    simp [prepend,List.append_assoc]

private theorem rename_push (t : Marked) (l : List Addr) (ρ : Nat → Nat) :
    (t.push l).rename ρ = (t.rename ρ).push l := by
  induction t generalizing ρ <;> simp_all [Marked.push,Marked.rename]

private inductive ImageSame : Image → Image → Prop where
  | index : ImageSame (.index k) (.index k)
  | actual : Same a b → ImageSame (.actual a) (.actual b)

private theorem lift_same (h : ∀ i, ImageSame (σ i) (τ i)) (k : Nat) :
    ImageSame (liftImage σ k) (liftImage τ k) := by
  cases k with
  | zero => exact .index
  | succ i =>
    have hi := h i
    cases hσ : σ i <;> cases hτ : τ i <;> rw [hσ,hτ] at hi <;> cases hi
    · simp only [liftImage,hσ,hτ]; exact .index
    · simp only [liftImage,hσ,hτ]; exact .actual (Same.rename (by assumption) Nat.succ)

private theorem subst_congr (h : Same a b) {σ τ : Nat → Image}
    (imgs : ∀ i, ImageSame (σ i) (τ i)) : Same (a.subst σ) (b.subst τ) := by
  induction h generalizing σ τ with
  | @var m n k h =>
    have hi := imgs k
    cases hσ : σ k <;> cases hτ : τ k <;> rw [hσ,hτ] at hi <;> cases hi
    · simpa [Marked.subst,hσ,hτ] using Same.var h
    · simp only [Marked.subst,hσ,hτ]
      apply push_congr (by assumption)
      intro p
      simp only [List.mem_append, List.mem_singleton, h.1, h.2 p]
  | lam h _ ih => exact .lam h (ih (lift_same imgs))
  | app h _ _ hf ha => exact .app h (hf imgs) (ha imgs)

theorem inst_congr (b : Same a a') (h : Same v v') : Same (inst a v) (inst a' v') := by
  apply subst_congr b
  intro k
  cases k
  · exact .actual h
  · exact .index

private def prefixImage (w : List Addr) : Image → Image
  | .index k => .index k
  | .actual a => .actual (a.push w)

private theorem lift_prefix (w : List Addr) (σ : Nat → Image) :
    liftImage (fun i => prefixImage w (σ i)) = fun i => prefixImage w (liftImage σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases h : σ i <;> simp [prefixImage,liftImage,h,rename_push]

private theorem subst_prefix (b : Marked) (σ : Nat → Image) (w : List Addr) :
    Same ((b.push w).subst (fun i => prefixImage w (σ i))) ((b.subst σ).push w) := by
  induction b generalizing σ with
  | var m k =>
    cases h : σ k with
    | index i => simpa [Marked.subst,Marked.push,h,prefixImage] using Same.refl ((Marked.var m i).push w)
    | actual a =>
      simp only [Marked.subst,Marked.push,h,prefixImage]
      rw [push_comp,push_comp]
      apply push_congr (Same.refl a)
      intro p
      change p ∈ (((w ++ m.copies) ++ [m.origin]) ++ w) ↔ p ∈ (w ++ (m.copies ++ [m.origin]))
      simp [List.mem_append,or_assoc,or_left_comm,or_comm]
  | lam m b ih =>
    simp only [Marked.push,Marked.subst,lift_prefix]
    exact .lam (SameMark.refl _) (ih _)
  | app m f a hf ha =>
    exact .app (SameMark.refl _) (hf _) (ha _)

/-- Repeating an ambient copy address can change the copy word, but not
the address membership observed at a node. -/
theorem inst_prefix (b a : Marked) (w : List Addr) :
    Same (inst (b.push w) (a.push w)) ((inst b a).push w) := by
  have h := subst_prefix b (fun | 0 => .actual a | k+1 => .index k) w
  have eq : (fun i => prefixImage w ((fun | 0 => .actual a | k+1 => .index k) i)) =
      (fun | 0 => .actual (a.push w) | k+1 => .index k) := by
    funext i
    cases i <;> rfl
  rw [eq] at h
  exact h

private theorem ren_comp (t : Marked) (ρ τ : Nat → Nat) :
    (t.rename ρ).rename τ = t.rename (fun i => τ (ρ i)) := by
  induction t generalizing ρ τ with
  | var => rfl
  | lam m b ih =>
    simp only [Marked.rename,ih]
    congr 2
    funext k
    cases k <;> rfl
  | app m f a hf ha => simp [Marked.rename,hf,ha]

private theorem subst_ren (t : Marked) (ρ : Nat → Nat) (σ : Nat → Image) :
    (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i)) := by
  induction t generalizing ρ σ with
  | var => rfl
  | lam m b ih =>
    simp only [Marked.rename,Marked.subst,ih]
    congr 2
    funext k
    cases k <;> rfl
  | app m f a hf ha => simp [Marked.rename,Marked.subst,hf,ha]

private def renImage (ρ : Nat → Nat) : Image → Image
  | .index k => .index (ρ k)
  | .actual a => .actual (a.rename ρ)

private theorem ren_subst (t : Marked) (σ : Nat → Image) (ρ : Nat → Nat) :
    (t.subst σ).rename ρ = t.subst (fun i => renImage ρ (σ i)) := by
  induction t generalizing σ ρ with
  | var m k => cases h : σ k <;> simp [Marked.subst,Marked.rename,h,renImage,rename_push]
  | lam m b ih =>
    simp only [Marked.rename,Marked.subst,ih]
    congr 2
    funext k
    cases k with
    | zero => rfl
    | succ i =>
      cases h : σ i <;> simp [liftImage,renImage,h,ren_comp] <;> rfl
  | app m f a hf ha => simp [Marked.rename,Marked.subst,hf,ha]

theorem rename_inst (b a : Marked) (ρ : Nat → Nat) :
    (inst b a).rename ρ = inst (b.rename (Term.liftRename ρ)) (a.rename ρ) := by
  unfold inst
  rw [ren_subst,subst_ren]
  congr 1
  funext k
  cases k <;> rfl

/-- The same source address contracts after reindexing free variables. -/
theorem rename_step (h : step s p = some s') (ρ : Nat → Nat) :
    step (s.rename ρ) p = some (s'.rename ρ) := by
  induction s generalizing p s' ρ with
  | var m k =>
    cases p with
    | nil => cases h
    | cons d p => cases d <;> cases h
  | lam m b ih =>
    cases p with
    | nil => cases h
    | cons d p =>
      cases d <;> try cases h
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at h
      obtain ⟨v,fire,rfl⟩ := h
      simp [Marked.rename,FiniteSourceHistory.step_body,ih fire]
  | app m f a hf ha =>
    cases p with
    | nil =>
      cases f <;> cases h
      exact congrArg some (rename_inst ..).symm
    | cons d p =>
      cases d with
      | body => cases f <;> cases h
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at h
        obtain ⟨v,fire,rfl⟩ := h
        simp [Marked.rename,FiniteSourceHistory.step_fn,hf fire]
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at h
        obtain ⟨v,fire,rfl⟩ := h
        simp [Marked.rename,FiniteSourceHistory.step_arg,ha fire]

/-- An inherited tag preserves the selected redex and its contractum
up to copy-address membership. -/
theorem prefix_step (h : step s p = some s') (w : List Addr) :
    ∃ t, step (s.push w) p = some t ∧ Same t (s'.push w) := by
  induction s generalizing p s' with
  | var m k =>
    cases p with
    | nil => cases h
    | cons d p => cases d <;> cases h
  | lam m b ih =>
    cases p with
    | nil => cases h
    | cons d p =>
      cases d <;> try cases h
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at h
      obtain ⟨v,fire,rfl⟩ := h
      obtain ⟨u,red,same⟩ := ih fire
      exact ⟨_,by simp [Marked.push,FiniteSourceHistory.step_body,red],.lam (SameMark.refl _) same⟩
  | app m f a hf ha =>
    cases p with
    | nil => cases f <;> cases h; exact ⟨_,rfl,inst_prefix ..⟩
    | cons d p =>
      cases d with
      | body => cases f <;> cases h
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at h
        obtain ⟨v,fire,rfl⟩ := h
        obtain ⟨u,red,same⟩ := hf fire
        exact ⟨_,by simp [Marked.push,FiniteSourceHistory.step_fn,red],
          .app (SameMark.refl _) same (Same.refl _)⟩
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at h
        obtain ⟨v,fire,rfl⟩ := h
        obtain ⟨u,red,same⟩ := ha fire
        exact ⟨_,by simp [Marked.push,FiniteSourceHistory.step_arg,red],
          .app (SameMark.refl _) (Same.refl _) same⟩

private theorem run_append (s : Marked) (ps qs : List Addr) :
    run s (ps ++ qs) = (run s ps).bind (fun t => run t qs) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => simp [run,ih,Option.bind_assoc]

private theorem run_body (m : Mark) (b : Marked) (ps : List Addr) :
    run (.lam m b) (ps.map (.body :: ·)) = (run b ps).map (.lam m) := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp [run,FiniteSourceHistory.step_body]
    cases h : step b p <;> simp [ih]

private theorem run_fn (m : Mark) (f a : Marked) (ps : List Addr) :
    run (.app m f a) (ps.map (.fn :: ·)) = (run f ps).map (.app m · a) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp [run,FiniteSourceHistory.step_fn]
    cases h : step f p <;> simp [ih]

private theorem run_arg (m : Mark) (f a : Marked) (ps : List Addr) :
    run (.app m f a) (ps.map (.arg :: ·)) = (run a ps).map (.app m f) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp [run,FiniteSourceHistory.step_arg]
    cases h : step a p <;> simp [ih]

/-- Addresses of the copies of the inner redex after substitution for the
selected index. At a variable occurrence, the argument starts at that leaf. -/
def residuals (p : Addr) (i : Nat) : Marked → List Addr
  | .var _ k => if k = i then [p] else []
  | .lam _ b => (residuals p (i+1) b).map (.body :: ·)
  | .app _ f a => ((residuals p i f).map (.fn :: ·)) ++ ((residuals p i a).map (.arg :: ·))

theorem residuals_iff (b : Marked) (i : Nat) (p q : Addr) :
    q ∈ residuals p i b ↔
      ∃ v, Source.subtermAt b.erase v = some (.var (i + v.count .body)) ∧ q = v ++ p := by
  induction b generalizing i q with
  | var m k =>
    constructor
    · intro h
      by_cases same : k = i
      · exact ⟨[],by simp [Marked.erase,Source.subtermAt,same],by simpa [residuals,same] using h⟩
      · simp [residuals,same] at h
    · rintro ⟨v,atV,rfl⟩
      cases v with
      | nil =>
        have eq : k = i := by simpa [Marked.erase,Source.subtermAt] using atV
        simp [residuals,eq]
      | cons d v => cases d <;> cases atV
  | lam m b ih =>
    constructor
    · intro h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := (ih _ _).mp hr
      exact ⟨.body :: v,by simpa [Marked.erase,Source.subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv,rfl⟩
    · rintro ⟨v,atV,rfl⟩
      cases v with
      | nil => cases atV
      | cons d v =>
        cases d <;> try cases atV
        exact List.mem_map.mpr ⟨v ++ p,(ih _ _).mpr ⟨v,by
          simpa [Marked.erase,Source.subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atV,rfl⟩,rfl⟩
  | app m f a hf ha =>
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        obtain ⟨v,hv,rfl⟩ := (hf _ _).mp hr
        exact ⟨.fn :: v,by simpa [Marked.erase,Source.subtermAt] using hv,rfl⟩
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        obtain ⟨v,hv,rfl⟩ := (ha _ _).mp hr
        exact ⟨.arg :: v,by simpa [Marked.erase,Source.subtermAt] using hv,rfl⟩
    · rintro ⟨v,atV,rfl⟩
      cases v with
      | nil => cases atV
      | cons d v =>
        cases d with
        | body => cases atV
        | fn => exact List.mem_append_left _ (List.mem_map.mpr ⟨v ++ p,
            (hf _ _).mpr ⟨v,by simpa [Marked.erase,Source.subtermAt] using atV,rfl⟩,rfl⟩)
        | arg => exact List.mem_append_right _ (List.mem_map.mpr ⟨v ++ p,
            (ha _ _).mpr ⟨v,by simpa [Marked.erase,Source.subtermAt] using atV,rfl⟩,rfl⟩)

private theorem subst_after_residuals (b : Marked) {σ τ : Nat → Image}
    (h : step a p = some a') (old : σ i = .actual a) (new : τ i = .actual a')
    (other : ∀ k, k ≠ i → σ k = τ k) :
    ∃ u, run (b.subst σ) (residuals p i b) = some u ∧ Same u (b.subst τ) := by
  induction b generalizing σ τ i a a' with
  | var m k =>
    by_cases selected : k = i
    · subst k
      obtain ⟨u,fire,eq⟩ := prefix_step h (m.copies ++ [m.origin])
      exact ⟨u,by simp [Marked.subst,residuals,old,run,fire],by simpa [Marked.subst,new] using eq⟩
    · have unchanged : (Marked.var m k).subst σ = (Marked.var m k).subst τ := by
        simp only [Marked.subst,other k selected]
      exact ⟨_,by simp [residuals,selected,run,unchanged],Same.refl _⟩
  | lam m b ih =>
    have old' : liftImage σ (i+1) = .actual (a.rename Nat.succ) := by simp [liftImage,old]
    have new' : liftImage τ (i+1) = .actual (a'.rename Nat.succ) := by simp [liftImage,new]
    have other' (k : Nat) (ne : k ≠ i+1) : liftImage σ k = liftImage τ k := by
      cases k with
      | zero => rfl
      | succ k =>
        have ne' : k ≠ i := fun eq => ne (congrArg Nat.succ eq)
        simp [liftImage,other k ne']
    obtain ⟨u,fire,eq⟩ := ih (rename_step h Nat.succ) old' new' other'
    exact ⟨.lam m u,by simp [residuals,Marked.subst,run_body,fire],.lam (SameMark.refl _) eq⟩
  | app m f a hf ha =>
    obtain ⟨f',fired,feq⟩ := hf h old new other
    obtain ⟨a',ared,aeq⟩ := ha h old new other
    exact ⟨.app m f' a',by simp [residuals,Marked.subst,run_append,run_fn,run_arg,fired,ared],
      .app (SameMark.refl _) feq aeq⟩

/-- After contracting the outer redex, contract just the copies of the
selected inner redex. The endpoint matches moving the inner step before
substitution, including origins and membership of every copy history. -/
theorem argument_residuals (h : step a p = some a') (b : Marked) :
    ∃ u, run (inst b a) (residuals p 0 b) = some u ∧ Same u (inst b a') := by
  apply subst_after_residuals b h rfl rfl
  intro k ne
  cases k
  · exact (ne rfl).elim
  · rfl

theorem permute (h : step a p = some a') (b : Marked) (m n : Mark) :
    run (.app m (.lam n b) a) [.arg :: p,[]] = some (inst b a') ∧
      ∃ u, run (.app m (.lam n b) a) ([] :: residuals p 0 b) = some u ∧ Same u (inst b a') := by
  constructor
  · have root : step (.app m (.lam n b) a') [] = some (inst b a') := rfl
    simp [run,FiniteSourceHistory.step_arg,h,root]
  · obtain ⟨u,fire,eq⟩ := argument_residuals h b
    have root : step (.app m (.lam n b) a) [] = some (inst b a) := rfl
    exact ⟨u,by simp [run,root,fire],eq⟩

/-- Identical subsequent source scripts remain legal even if some inherited
copy addresses now occur at different positions in the copy word. -/
theorem step_same (same : Same s t) (h : step s p = some u) :
    ∃ v, step t p = some v ∧ Same u v := by
  induction same generalizing p u with
  | var mark =>
    cases p with
    | nil => cases h
    | cons d p => cases d <;> cases h
  | lam mark _ ih =>
    cases p with
    | nil => cases h
    | cons d p =>
      cases d <;> try cases h
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at h
      obtain ⟨u,fire,rfl⟩ := h
      obtain ⟨v,red,same⟩ := ih fire
      exact ⟨_,by simp [FiniteSourceHistory.step_body,red],.lam mark same⟩
  | app mark sf sa hf ha =>
    cases p with
    | nil =>
      cases sf <;> cases h
      exact ⟨_,rfl,inst_congr (by assumption) sa⟩
    | cons d p =>
      cases d with
      | body => cases sf <;> cases h
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at h
        obtain ⟨u,fire,rfl⟩ := h
        obtain ⟨v,red,same⟩ := hf fire
        exact ⟨_,by simp [FiniteSourceHistory.step_fn,red],.app mark same sa⟩
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at h
        obtain ⟨u,fire,rfl⟩ := h
        obtain ⟨v,red,same⟩ := ha fire
        exact ⟨_,by simp [FiniteSourceHistory.step_arg,red],.app mark sf same⟩

theorem run_same (same : Same s t) (h : run s ps = some u) :
    ∃ v, run t ps = some v ∧ Same u v := by
  induction ps generalizing s t with
  | nil => cases h; exact ⟨_,rfl,same⟩
  | cons p ps ih =>
    obtain ⟨mid,fire,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next,red,eq⟩ := step_same same fire
    obtain ⟨v,rest,eq⟩ := ih eq tail
    exact ⟨v,by simp [run,red,rest],eq⟩


/-- A marked one-hole source context. The hole may occur under lambdas;
open fragments keep their actual de Bruijn indices. -/
inductive Context where
  | hole
  | lam (m : Mark) (body : Context)
  | fn (m : Mark) (fn : Context) (arg : Marked)
  | arg (m : Mark) (fn : Marked) (arg : Context)

def Context.plug : Context → Marked → Marked
  | .hole, t => t
  | .lam m c, t => .lam m (c.plug t)
  | .fn m c a, t => .app m (c.plug t) a
  | .arg m f c, t => .app m f (c.plug t)

def Context.path : Context → Addr
  | .hole => []
  | .lam _ c => .body :: c.path
  | .fn _ c _ => .fn :: c.path
  | .arg _ _ c => .arg :: c.path

theorem Context.same (c : Context) (h : Same a b) : Same (c.plug a) (c.plug b) := by
  induction c with
  | hole => exact h
  | lam _ _ ih => exact .lam (SameMark.refl _) ih
  | fn _ _ _ ih => exact .app (SameMark.refl _) ih (Same.refl _)
  | arg _ _ _ ih => exact .app (SameMark.refl _) (Same.refl _) ih

theorem Context.run (c : Context) (s : Marked) (ps : List Addr) :
    FiniteSourceHistory.run (c.plug s) (ps.map (c.path ++ ·)) =
      (FiniteSourceHistory.run s ps).map c.plug := by
  have map_cons (d : Branch) (p : Addr) :
      ps.map ((d::p) ++ ·) = (ps.map (p ++ ·)).map (d :: ·) :=
    by rw [List.map_map]; rfl
  induction c with
  | hole => simp [Context.plug,Context.path]
  | lam m c ih => rw [Context.plug,Context.path,map_cons,run_body,ih,Option.map_map]; rfl
  | fn m c a ih => rw [Context.plug,Context.path,map_cons,run_fn,ih,Option.map_map]; rfl
  | arg m f c ih => rw [Context.plug,Context.path,map_cons,run_arg,ih,Option.map_map]; rfl

/-- Lift the local permutation into any enclosing source context. A
common suffix may be replayed from either resulting marked state. -/
theorem contextual_permute (h : step a p = some a') (b : Marked) (m n : Mark) (c : Context) :
    run (c.plug (.app m (.lam n b) a)) ([.arg :: p,[]].map (c.path ++ ·)) = some (c.plug (inst b a')) ∧
      ∃ u, run (c.plug (.app m (.lam n b) a)) (([] :: residuals p 0 b).map (c.path ++ ·)) = some u ∧
        Same u (c.plug (inst b a')) := by
  obtain ⟨first,u,second,eq⟩ := permute h b m n
  exact ⟨by rw [c.run,first]; rfl, c.plug u,by rw [c.run,second]; rfl,c.same eq⟩

namespace Regression

private def term : Term :=
  .app (.lam (.app (.var 0) (.lam (.var 1)))) (.app (.lam (.var 0)) (.lam (.var 0)))

private def start := FiniteSourceHistory.initial term
private def innerFirst := [[Branch.arg],[]]
private def outerFirst := [[],[Branch.fn],[Branch.arg,Branch.body]]

/-- Both copies reduce, including the one under the surviving λ. The
ordinary terms agree while the raw provenance words do not. -/
theorem nested_copy :
    ∃ left right, run start innerFirst = some left ∧ run start outerFirst = some right ∧
      Same right left ∧ left ≠ right := by
  have same (m n : Mark) (b a a' : Marked) (shape : start = .app m (.lam n b) a)
      (step₁ : step a [] = some a') (addrs : residuals [] 0 b = [[.fn],[.arg,.body]]) :
      ∃ left right, run start innerFirst = some left ∧ run start outerFirst = some right ∧ Same right left := by
    rw [shape]
    obtain ⟨left, right, steps, eq⟩ := permute step₁ b m n
    exact ⟨inst b a',right,left,by simpa [outerFirst,addrs] using steps,eq⟩
  obtain ⟨left,right,l,r,h⟩ := same _ _ _ _ _ rfl rfl rfl
  have ne : run start innerFirst ≠ run start outerFirst := by decide +kernel
  exact ⟨left,right,l,r,h,fun eq => ne (l.trans (congrArg some eq) |>.trans r.symm)⟩

end Regression

end S8S10.PortOrigin.MarkedArgumentResiduals
