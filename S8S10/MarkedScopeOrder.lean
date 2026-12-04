import S8S10.SurvivingPortBindings

namespace S8S10.PortOrigin.MarkedScopeOrder

open Development (Mark Marked Image)
open Source (Addr)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial Reach step)
open SourceMarkWords (Word code)

/-- A separator starts each address, including the last one. Ordinary
    address prefixes can therefore be compared within a copy. -/
abbrev Path := List (Option Branch)
def pieces (w : Word) : Path := w.flatMap fun p => none :: p.map some
def path (m : Mark) := pieces (code m)

theorem inserted (u v : Mark) : path (Lineage.inserted u v) = path u ++ path v := by
  simp [path,pieces,Lineage.inserted,code,List.append_assoc]

def root : Marked → Mark
  | .var m _ | .lam m _ | .app m _ _ => m

abbrev top (s : Marked) := path (root s)
def Below (a b : Path) := a <+: b ∧ a.length < b.length
def Apart (a b : Path) := ¬ a <+: b ∧ ¬ b <+: a

private theorem Below.extend (h : Below a b) (more : b <+: c) : Below a c :=
  ⟨h.1.trans more,Nat.lt_of_lt_of_le h.2 more.length_le⟩

/-- The first differing edges are the function and argument of one APP. -/
def before : Path → Path → Bool
  | a::as_, b::bs => if a = b then before as_ bs else a == some .fn && b == some .arg
  | _,_ => false

@[simp] private theorem before_append (p a b : Path) : before (p ++ a) (p ++ b) = before a b := by
  induction p with
  | nil => rfl
  | cons d ds ih => simp [before,ih]

private theorem left_extend (h : before a b = true) (l : a <+: x) (r : b <+: y) : before x y = true := by
  obtain ⟨p,rfl⟩ := l
  obtain ⟨q,rfl⟩ := r
  induction a generalizing b with
  | nil => cases b <;> cases h
  | cons d ds ih => cases b with
    | nil => cases h
    | cons e es => by_cases eq : d = e <;> simp_all [before]

private theorem separate (h : before a b = true) : Apart a b := by
  induction a generalizing b with
  | nil => cases b <;> cases h
  | cons d ds ih => cases b with
    | nil => cases h
    | cons e es =>
      by_cases eq : d = e
      · subst e; simpa [Apart] using ih (by simpa [before] using h)
      · simp [Apart,eq,Ne.symm eq]

def Ordered : Marked → Prop
  | .var _ _ => True
  | .lam m s => Below (path m) (top s) ∧ Ordered s
  | .app m f a => Below (path m) (top f) ∧ Below (path m) (top a) ∧ before (top f) (top a) = true ∧ Ordered f ∧ Ordered a

private theorem root_stamp (t : Term) (base : Addr) : top (CompiledForkBeta.stamp base t) = none :: base.map some := by
  cases t <;> simp [top,root,CompiledForkBeta.stamp,path,code,pieces]

private theorem stamp (t : Term) (base : Addr) : Ordered (CompiledForkBeta.stamp base t) := by
  have child (base : Addr) (d : Branch) : Below (path ⟨base,[]⟩) (none :: (base ++ [d]).map some) := by
    simp [path,code,pieces,Below,List.prefix_append]
  induction t generalizing base with
  | var => trivial
  | lam b ih =>
    exact ⟨(root_stamp ..) ▸ child _ .body,ih _⟩
  | app f a hf ha =>
    refine ⟨(root_stamp ..) ▸ child _ .fn,(root_stamp ..) ▸ child _ .arg,?_,hf _,ha _⟩
    rw [root_stamp,root_stamp]
    simp [before]

private theorem rename_top (s : Marked) (ρ : Nat → Nat) : top (s.rename ρ) = top s := by cases s <;> rfl
private theorem rename (s : Marked) (ρ : Nat → Nat) : Ordered (s.rename ρ) ↔ Ordered s := by
  induction s generalizing ρ with
  | var => rfl
  | lam m s ih => simp [Marked.rename,Ordered,rename_top,ih]
  | app m f a hf ha => simp [Marked.rename,Ordered,rename_top,hf,ha]

private theorem top_push (s : Marked) (w : Word) : top (s.push w) = pieces w ++ top s := by
  have one (m : Mark) : path ⟨m.origin,w ++ m.copies⟩ = pieces w ++ path m := by
    simp [path,code,pieces,List.append_assoc]
  cases s <;> apply one

private theorem push (s : Marked) (w : Word) : Ordered (s.push w) ↔ Ordered s := by
  have node (m : Mark) : path ⟨m.origin,w ++ m.copies⟩ = pieces w ++ path m := by
    simp [path,code,pieces,List.append_assoc]
  induction s with
  | var => rfl
  | lam m s ih =>
    change (Below (path ⟨_,w ++ m.copies⟩) (top (s.push w)) ∧ Ordered (s.push w)) ↔ _
    simp [Ordered,node,ih,top_push,Below]
  | app m f a hf ha =>
    change (Below (path ⟨_,w ++ m.copies⟩) _ ∧ Below (path ⟨_,w ++ m.copies⟩) _ ∧
      before (top (f.push w)) (top (a.push w)) = true ∧ Ordered (f.push w) ∧ Ordered (a.push w)) ↔ _
    simp [Ordered,node,hf,ha,top_push,Below]

private theorem subst (s : Marked) (ok : Ordered s) (σ : Nat → Image)
    (images : ∀ k a, σ k = .actual a → Ordered a) : Ordered (s.subst σ) ∧ top s <+: top (s.subst σ) := by
  induction s generalizing σ with
  | var m k =>
    cases e : σ k with
    | index => exact ⟨by simp [Marked.subst,e,Ordered],by simp [Marked.subst,e,top,root]⟩
    | actual a =>
      simp only [Marked.subst,e,push,top_push]
      exact ⟨images k a e,List.prefix_append ..⟩
  | lam m s ih =>
    obtain ⟨good,ext⟩ := ih ok.2 (Development.liftImage σ) (by
      intro k t h; cases k with
      | zero => contradiction
      | succ k =>
        cases e : σ k with
        | index => simp [Development.liftImage,e] at h
        | actual a => simp [Development.liftImage,e] at h; subst t; exact (rename ..).mpr (images k a e))
    exact ⟨⟨ok.1.extend ext,good⟩,List.prefix_refl _⟩
  | app m f a hf ha =>
    obtain ⟨l,el⟩ := hf ok.2.2.2.1 σ images
    obtain ⟨r,er⟩ := ha ok.2.2.2.2 σ images
    exact ⟨⟨ok.1.extend el,ok.2.1.extend er,left_extend ok.2.2.1 el er,l,r⟩,List.prefix_refl _⟩

theorem one (ok : Ordered s) (fire : step s cut = some u) : Ordered u ∧ top s <+: top u := by
  induction cut generalizing s u with
  | nil =>
    cases s with
    | var | lam => cases fire
    | app m f a =>
      cases f with
      | var | app => cases fire
      | lam l b =>
        cases fire
        have h := subst b ok.2.2.2.1.2 (fun | 0 => .actual a | k+1 => .index k) (by
          intro k z h; cases k <;> cases h; exact ok.2.2.2.2)
        exact ⟨h.1,ok.1.1.trans (ok.2.2.2.1.1.1.trans h.2)⟩
  | cons d cut ih =>
    cases s with
    | var => cases d <;> cases fire
    | lam m s =>
      cases d <;> try contradiction
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at fire
      obtain ⟨v,f,rfl⟩ := fire
      obtain ⟨good,ext⟩ := ih ok.2 f
      exact ⟨⟨ok.1.extend ext,good⟩,List.prefix_refl _⟩
    | app m f a =>
      cases d with
      | body => cases f <;> cases fire
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at fire
        obtain ⟨v,take,rfl⟩ := fire
        obtain ⟨good,ext⟩ := ih ok.2.2.2.1 take
        exact ⟨⟨ok.1.extend ext,ok.2.1,left_extend ok.2.2.1 ext (List.prefix_refl _),good,ok.2.2.2.2⟩,List.prefix_refl _⟩
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at fire
        obtain ⟨v,take,rfl⟩ := fire
        obtain ⟨good,ext⟩ := ih ok.2.2.2.2 take
        exact ⟨⟨ok.1,ok.2.1.extend ext,left_extend ok.2.2.1 (List.prefix_refl _) ext,ok.2.2.2.1,good⟩,List.prefix_refl _⟩

theorem reachable (hist : Reach (initial t) s) : Ordered s := by
  have first := CompiledForkBeta.initial_subtree t []
  have atRoot : Source.subtermAt t [] = some t := by cases t <;> rfl
  rw [atRoot] at first
  have nilSub (s : Marked) : RepeatedLocalHistory.subtree s [] = some s := by cases s <;> rfl
  rw [nilSub] at first
  have start : Ordered (initial t) := (Option.some.inj first) ▸ stamp t []
  have go {a b} (trace : Reach a b) : Ordered a → Ordered b := by
    induction trace with
    | refl => exact id
    | cons fire _ ih => exact fun ok => ih (one ok fire).1
  exact go hist start

private theorem nil_read (s : Marked) : markAt s [] = some (root s) := by cases s <;> rfl

private theorem under_root (ok : Ordered s) (hit : markAt s p = some m) : top s <+: path m := by
  induction p generalizing s with
  | nil => rw [nil_read] at hit; cases hit; exact List.prefix_refl _
  | cons d p ih =>
    cases s with
    | var => cases d <;> cases hit
    | lam m s =>
      cases d with
      | body => exact ok.1.1.trans (ih ok.2 hit)
      | fn | arg => cases hit
    | app m f a =>
      cases d with
      | body => cases hit
      | fn => exact ok.1.1.trans (ih ok.2.2.2.1 hit)
      | arg => exact ok.2.1.1.trans (ih ok.2.2.2.2 hit)

private theorem longer (ok : Ordered s) (hit : markAt s (d :: p) = some m) : (top s).length < (path m).length := by
  cases s with
  | var => cases d <;> cases hit
  | lam m s =>
    cases d with
    | body => exact (ok.1.extend (under_root ok.2 hit)).2
    | fn | arg => cases hit
  | app m f a =>
    cases d with
    | body => cases hit
    | fn => exact (ok.1.extend (under_root ok.2.2.2.1 hit)).2
    | arg => exact (ok.2.1.extend (under_root ok.2.2.2.2 hit)).2

/-- Among live marks the expanded source paths reflect and preserve the
    entire syntactic ancestor relation, at any finite marked reduct. -/
theorem prefix_iff (ok : Ordered s) (left : markAt s p = some a) (right : markAt s q = some b) :
    path a <+: path b ↔ p <+: q := by
  induction p generalizing s q with
  | nil => rw [nil_read] at left; cases left; exact ⟨fun _ => by simp,fun _ => under_root ok right⟩
  | cons d p ih =>
    cases q with
    | nil =>
      rw [nil_read] at right; cases right
      exact ⟨fun h => False.elim (Nat.not_lt_of_ge h.length_le (longer ok left)),fun h => by simp at h⟩
    | cons e q =>
      cases s with
      | var => cases d <;> cases left
      | lam l s =>
        cases d <;> cases e <;> first | contradiction | simpa using ih ok.2 left right
      | app m f s =>
        have split {y z : Mark} {p q : Addr} (l : markAt f p = some y) (r : markAt s q = some z) : Apart (path y) (path z) :=
          separate (left_extend ok.2.2.1 (under_root ok.2.2.2.1 l) (under_root ok.2.2.2.2 r))
        cases d <;> cases e <;> try contradiction
        · simpa using ih ok.2.2.2.1 left right
        · simp [(split left right).1]
        · simp [(split right left).2]
        · simpa using ih ok.2.2.2.2 left right

theorem ordered_subtree (ok : Ordered s) (atPos : RepeatedLocalHistory.subtree s p = some obj) : Ordered obj := by
  induction p generalizing s with
  | nil => cases s <;> cases atPos <;> exact ok
  | cons d p ih =>
    cases s with
    | var => cases d <;> cases atPos
    | lam m s => cases d <;> first | exact ih ok.2 atPos | cases atPos
    | app m f a => cases d <;> first | exact ih ok.2.2.2.1 atPos | exact ih ok.2.2.2.2 atPos | cases atPos

theorem across_application (ok : Ordered (.app app f a)) (l : markAt f p = some m) (r : markAt a q = some n) :
    before (path m) (path n) = true := left_extend ok.2.2.1 (under_root ok.2.2.2.1 l) (under_root ok.2.2.2.2 r)

end S8S10.PortOrigin.MarkedScopeOrder
