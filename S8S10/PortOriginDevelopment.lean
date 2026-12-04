import S8S10.PortOriginSource

namespace S8S10.PortOrigin.Development

open Source (Addr)

/-- Every surviving node keeps its input path. The list records the original
variable-use slots through which copies of that node were inserted, outermost first. -/
structure Mark where
  origin : Addr
  copies : List Addr
  deriving DecidableEq, Repr

inductive Marked where
  | var (m : Mark) (index : Nat)
  | lam (m : Mark) (body : Marked)
  | app (m : Mark) (fn arg : Marked)
  deriving DecidableEq, Repr

def Marked.erase : Marked → Term
  | .var _ k => .var k
  | .lam _ b => .lam b.erase
  | .app _ f a => .app f.erase a.erase

end S8S10.PortOrigin.Development

namespace S8S10.PortOrigin.RepeatedSource
open Development (Marked Mark)
open Source (Addr)

def markAt : Marked → Addr → Option Mark
  | .var m _, [] | .lam m _, [] | .app m _ _, [] => some m
  | .lam _ b, .body :: p => markAt b p
  | .app _ f _, .fn :: p => markAt f p
  | .app _ _ a, .arg :: p => markAt a p
  | _, _ => none

end S8S10.PortOrigin.RepeatedSource

namespace S8S10.PortOrigin.Development
open Source (Addr)
open RepeatedSource (markAt)

private def Mark.push (tags : List Addr) (m : Mark) : Mark :=
  {m with copies := tags ++ m.copies}

def Marked.push (tags : List Addr) : Marked → Marked
  | .var m k => .var (m.push tags) k
  | .lam m b => .lam (m.push tags) (b.push tags)
  | .app m f a => .app (m.push tags) (f.push tags) (a.push tags)

private theorem erase_push (tags : List Addr) (t : Marked) : (t.push tags).erase = t.erase := by
  induction t <;> simp_all [Marked.push, Marked.erase]

def Marked.rename (ρ : Nat → Nat) : Marked → Marked
  | .var m k => .var m (ρ k)
  | .lam m b => .lam m (b.rename (Term.liftRename ρ))
  | .app m f a => .app m (f.rename ρ) (a.rename ρ)

private theorem erase_rename (ρ : Nat → Nat) (t : Marked) :
    (t.rename ρ).erase = t.erase.rename ρ := by
  induction t generalizing ρ <;> simp_all [Marked.rename, Marked.erase, Term.rename]

/-- Distinguish reindexing an existing variable from substituting an actual. -/
inductive Image where
  | index (k : Nat)
  | actual (a : Marked)

private def Image.erase : Image → Term
  | .index k => .var k
  | .actual a => a.erase

def liftImage (σ : Nat → Image) : Nat → Image
  | 0 => .index 0
  | k+1 => match σ k with
    | .index n => .index (n+1)
    | .actual a => .actual (a.rename Nat.succ)

private theorem erase_lift (σ : Nat → Image) :
    (fun k => (liftImage σ k).erase) = Term.liftSubst (fun k => (σ k).erase) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => cases h : σ k <;> simp [liftImage, Term.liftSubst, Image.erase, h,
      Term.rename, erase_rename]

def Marked.subst (σ : Nat → Image) : Marked → Marked
  | .var m k => match σ k with
    | .index n => .var m n
    | .actual a => a.push (m.copies ++ [m.origin])
  | .lam m b => .lam m (b.subst (liftImage σ))
  | .app m f a => .app m (f.subst σ) (a.subst σ)

private theorem erase_subst (σ : Nat → Image) (t : Marked) :
    (t.subst σ).erase = t.erase.substitute (fun k => (σ k).erase) := by
  induction t generalizing σ with
  | var m k => cases h : σ k <;> simp [Marked.subst, Marked.erase, Term.substitute, h,
      Image.erase, erase_push]
  | lam m b ih => simp [Marked.subst, Term.substitute, Marked.erase, ih, erase_lift]
  | app m f a hf ha => simp [Marked.subst, Term.substitute, Marked.erase, hf, ha]

def inst (b a : Marked) := b.subst (fun | 0 => .actual a | k+1 => .index k)

private theorem mark_rename (a : Marked) (ρ : Nat → Nat) (p : Addr) :
    markAt (a.rename ρ) p = markAt a p := by
  induction a generalizing ρ p with
  | var => cases p with | nil => rfl | cons d ds => cases d <;> rfl
  | lam m b ih =>
    cases p with | nil => rfl | cons d ds => cases d <;> first | rfl | exact ih ..
  | app m f b hf hb =>
    cases p with | nil => rfl | cons d ds => cases d <;> first | rfl | exact hf .. | exact hb ..

private theorem mark_push (a : Marked) (tags : List Addr) (p : Addr) :
    markAt (a.push tags) p = (markAt a p).map (Mark.push tags) := by
  induction a generalizing p with
  | var => cases p with | nil => rfl | cons d ds => cases d <;> rfl
  | lam m b ih =>
    cases p with | nil => rfl | cons d ds => cases d <;> first | rfl | exact ih ..
  | app m f b hf hb =>
    cases p with | nil => rfl | cons d ds => cases d <;> first | rfl | exact hf .. | exact hb ..

private theorem subst_use (b a : Marked) (σ : Nat → Image) (i : Nat)
    (image : σ i = .actual a) (v p : Addr) (m : Mark)
    (variableAt : Source.subtermAt b.erase v = some (.var (i + v.count .body)))
    (origin : markAt b v = some m) :
    markAt (b.subst σ) (v ++ p) = (markAt a p).map (Mark.push (m.copies ++ [m.origin])) := by
  induction b generalizing σ i a v with
  | var name k =>
    cases v with
    | nil =>
      obtain rfl : k = i := by simpa [Marked.erase,Source.subtermAt] using variableAt
      cases origin
      simpa only [Marked.subst,image,List.nil_append] using mark_push a _ p
    | cons d v => cases d <;> cases variableAt
  | lam name b ih =>
    cases v with
    | nil => cases variableAt
    | cons d v =>
      cases d with
      | body =>
        exact (ih (a.rename Nat.succ) (liftImage σ) (i+1) (by simp only [liftImage,image]) v
          (by simpa [Marked.erase,Source.subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using variableAt)
          origin).trans (congrArg _ (mark_rename a Nat.succ p))
      | fn | arg => cases variableAt
  | app name f a hf ha =>
    cases v with
    | nil => cases variableAt
    | cons d v =>
      cases d with
      | body => cases variableAt
      | fn => exact hf _ _ _ image v (by simpa [Source.subtermAt,Marked.erase] using variableAt) origin
      | arg => exact ha _ _ _ image v (by simpa [Source.subtermAt,Marked.erase] using variableAt) origin

/-- The actual is inserted at the use selected by its de Bruijn index.
    Reading any address inside it recovers the use history followed by the
    actual's old history, even under intervening lambdas and on open terms. -/
theorem mark_after_inst (b a : Marked) (v p : Addr) (m : Mark)
    (variableAt : Source.subtermAt b.erase v = some (.var (v.count .body)))
    (origin : markAt b v = some m) :
    markAt (inst b a) (v ++ p) = (markAt a p).map (fun old =>
      {old with copies := (m.copies ++ [m.origin]) ++ old.copies}) :=
  subst_use b a _ 0 rfl v p m (by simpa using variableAt) origin

theorem erase_inst (b a : Marked) :
    (inst b a).erase = b.erase.instantiate a.erase := by
  unfold inst Term.instantiate
  rw [erase_subst]
  congr 1
  funext k
  cases k <;> rfl

private def finishApp (m : Mark) (selected : Bool) (f a : Marked) : Marked :=
  match selected, f with
  | true, .lam _ b => inst b a
  | _, _ => .app m f a

/-- Bottom-up development contracts the residual of each selected *input* beta redex.
The original function must be a lambda: a redex newly exposed by development
of the function is never contracted here. -/
private def develop (cuts : List Addr) (p : Addr) : Term → Marked
  | .var k => .var ⟨p, []⟩ k
  | .lam b => .lam ⟨p, []⟩ (develop cuts (p ++ [.body]) b)
  | .app f a => finishApp ⟨p, []⟩ (f.isLam && cuts.contains p)
      (develop cuts (p ++ [.fn]) f) (develop cuts (p ++ [.arg]) a)

def run (source : Term) (cuts : List Addr) : Marked := develop cuts [] source

private theorem appendReduces (first : Term.Reduces a b) (rest : Term.Reduces b c) :
    Term.Reduces a c := by
  induction first with
  | refl => exact rest
  | step beta _ ih => exact .step beta (ih rest)

private theorem liftReduces (f : Term → Term)
    (lift : ∀ {a b}, a.Beta b → (f a).Beta (f b)) (steps : Term.Reduces t u) :
    (f t).Reduces (f u) := by
  induction steps with
  | refl => exact .refl _
  | step beta _ ih => exact .step (lift beta) ih

private theorem finish_sound (m : Mark) (active : Bool) (f a : Marked) :
    (Term.app f.erase a.erase).Reduces (finishApp m active f a).erase := by
  cases active <;> cases f <;> first | exact .refl _ | skip
  simp only [finishApp, erase_inst, Marked.erase]
  exact .step (.contract _ _) (.refl _)

private theorem develop_sound (cuts : List Addr) (p : Addr) (source : Term) :
    source.Reduces (develop cuts p source).erase := by
  induction source generalizing p with
  | var => exact .refl _
  | lam b ih => exact liftReduces Term.lam Term.Beta.body (ih (p ++ [.body]))
  | app f a hf ha =>
    exact appendReduces (liftReduces (Term.app · a) Term.Beta.fn (hf (p ++ [.fn])))
      (appendReduces (liftReduces (Term.app _) Term.Beta.arg (ha (p ++ [.arg])))
        (finish_sound ..))

theorem run_sound (source : Term) (cuts : List Addr) :
    source.Reduces (run source cuts).erase := develop_sound cuts [] source

structure Row where
  origin : Addr
  atPath : Addr
  copies : List Addr
  deriving DecidableEq, Repr

def collect (p : Addr) : Marked → List Row
  | .var m _ => [⟨m.origin, p, m.copies⟩]
  | .lam m b => ⟨m.origin, p, m.copies⟩ :: collect (p ++ [.body]) b
  | .app m f a => ⟨m.origin, p, m.copies⟩ ::
      (collect (p ++ [.fn]) f ++ collect (p ++ [.arg]) a)

def rows (source : Term) (cuts : List Addr) : List Row := collect [] (run source cuts)

theorem open_erase : (run Source.openSource [[], Source.innerRedex]).erase = Source.developed := rfl

theorem passive_erase : (run Source.idTerm []).erase = Source.idTerm := rfl

/-- Copied addresses and the use sequence are read directly from the development. -/
theorem open_rows (i j : Bool) :
    let rs := rows Source.openSource [[], Source.innerRedex]
    ⟨Source.originalY, Source.copyY i, [Source.outerSite i]⟩ ∈ rs ∧
    ⟨Source.originalZ, Source.copyZ i j, [Source.outerSite i, Source.innerSite j]⟩ ∈ rs ∧
    ⟨Source.originalZ ++ [.body], Source.openOccurrence i j,
        [Source.outerSite i, Source.innerSite j]⟩ ∈ rs := by
  cases i <;> cases j <;> decide

end S8S10.PortOrigin.Development
