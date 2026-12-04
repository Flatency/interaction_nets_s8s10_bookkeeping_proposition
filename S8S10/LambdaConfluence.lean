import S8S10.LambdaSubstitution

namespace S8S10.Term

/-- One simultaneous contraction, possibly reducing under every binder. An
    existing redex may be contracted even when its children also take a step. -/
private inductive Parallel : Term → Term → Prop
  | var (i) : Parallel (.var i) (.var i)
  | lam : Parallel b b' → Parallel (.lam b) (.lam b')
  | app : Parallel f f' → Parallel a a' → Parallel (.app f a) (.app f' a')
  | beta : Parallel b b' → Parallel a a' → Parallel (.app (.lam b) a) (b'.instantiate a')

private theorem par_refl (t : Term) : Parallel t t := by
  induction t with
  | var i => exact .var i
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha

private theorem par_rename (h : Parallel s t) (ρ : Nat → Nat) : Parallel (s.rename ρ) (t.rename ρ) := by
  induction h generalizing ρ with
  | var i => exact .var (ρ i)
  | lam _ ih => exact .lam (ih _)
  | app _ _ ihf iha => exact .app (ihf _) (iha _)
  | beta _ _ ihb iha =>
    rw [rename_instantiate]
    exact .beta (ihb _) (iha _)

private theorem par_substitute (h : Parallel s t) {σ τ : Nat → Term}
    (point : ∀ i, Parallel (σ i) (τ i)) : Parallel (s.substitute σ) (t.substitute τ) := by
  have lift {v w : Nat → Term} (hw : ∀ i, Parallel (v i) (w i)) (i : Nat) :
      Parallel (liftSubst v i) (liftSubst w i) := by
    cases i with
    | zero => exact .var 0
    | succ i => exact par_rename (hw i) _
  induction h generalizing σ τ with
  | var i => exact point i
  | lam _ ih => exact .lam (ih (lift point))
  | app _ _ ihf iha => exact .app (ihf point) (iha point)
  | beta _ _ ihb iha =>
    rw [substitute_instantiate]
    exact .beta (ihb (lift point)) (iha point)

private theorem par_inst (body : Parallel b b') (arg : Parallel a a') :
    Parallel (b.instantiate a) (b'.instantiate a') := by
  apply par_substitute body
  intro i
  cases i with
  | zero => exact arg
  | succ i => exact .var i

/-- Takahashi's complete development contracts the redexes present in the
    input and leaves redexes freshly created outside these positions. -/
private def develop : Term → Term
  | .var i => .var i
  | .lam b => .lam (develop b)
  | .app (.lam b) a => (develop b).instantiate (develop a)
  | .app f a => .app (develop f) (develop a)

private theorem triangle (edge : Parallel s u) : Parallel u (develop s) := by
  induction edge with
  | var i => exact .var i
  | lam _ ih => exact .lam ih
  | @app f f' a a' func arg ihf iha =>
    cases f with
    | var | app => exact .app ihf iha
    | lam b =>
      cases func with
      | lam inside => cases ihf with
        | lam body => exact .beta body iha
  | beta _ _ ihb iha => exact par_inst ihb iha

private inductive ParallelStar : Term → Term → Prop
  | refl (t) : ParallelStar t t
  | step : Parallel s t → ParallelStar t u → ParallelStar s u

private theorem parallel_of_beta (h : Beta s t) : Parallel s t := by
  induction h with
  | contract b a => exact .beta (par_refl b) (par_refl a)
  | body _ ih => exact .lam ih
  | fn _ ih => exact .app ih (par_refl _)
  | arg _ ih => exact .app (par_refl _) ih

private theorem star_of_reduces (h : Reduces s t) : ParallelStar s t := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (parallel_of_beta h) ih

theorem Reduces.trans (h : Reduces s t) (k : Reduces t u) : Reduces s u := by
  induction h with
  | refl => exact k
  | step first _ ih => exact .step first (ih k)

private theorem context (f : Term → Term) (preserves : ∀ {x y}, Beta x y → Beta (f x) (f y))
    (h : Reduces s t) : Reduces (f s) (f t) := by
  induction h with
  | refl => exact .refl _
  | step first _ ih => exact .step (preserves first) ih

private theorem reduces_of_parallel (h : Parallel s t) : Reduces s t := by
  have both {f f' a a'} (func : Reduces f f') (arg : Reduces a a') : Reduces (.app f a) (.app f' a') :=
    (context (.app · a) Beta.fn func).trans (context (.app f') Beta.arg arg)
  induction h with
  | var => exact .refl _
  | lam _ ih => exact context .lam Beta.body ih
  | app _ _ ihf iha => exact both ihf iha
  | beta _ _ ihb iha => exact (both (context .lam Beta.body ihb) iha).trans (.step (.contract _ _) (.refl _))

private theorem reduces_of_star (h : ParallelStar s t) : Reduces s t := by
  induction h with
  | refl => exact .refl _
  | step first _ ih => exact (reduces_of_parallel first).trans ih

private theorem strip (path : ParallelStar s t) (side : Parallel s u) :
    ∃ v, Parallel t v ∧ ParallelStar u v := by
  induction path generalizing u with
  | refl => exact ⟨_,side,.refl _⟩
  | step first _ ih =>
    obtain ⟨v,edge,rest⟩ := ih (triangle first)
    exact ⟨v,edge,.step (triangle side) rest⟩

private theorem join_star (left : ParallelStar s t) (right : ParallelStar s u) :
    ∃ v, ParallelStar t v ∧ ParallelStar u v := by
  induction left generalizing u with
  | refl => exact ⟨_,right,.refl _⟩
  | step first _ ih =>
    obtain ⟨w,across,tail⟩ := strip right first
    obtain ⟨v,tv,wv⟩ := ih tail
    exact ⟨v,tv,.step across wv⟩

/-- Any two finite full beta reductions out of the same open or closed term
    have a common reduct. The join itself need not be normal. -/
theorem Reduces.confluent (left : Reduces s t) (right : Reduces s u) :
    ∃ v, Reduces t v ∧ Reduces u v := by
  obtain ⟨v,tv,uv⟩ := join_star (star_of_reduces left) (star_of_reduces right)
  exact ⟨v,reduces_of_star tv,reduces_of_star uv⟩

private theorem normal_stays (h : Reduces s t) (normal : s.normal = true) : s = t := by
  cases h with
  | refl => rfl
  | step edge _ => exact False.elim ((normal_iff_no_beta _).mp normal _ edge)

theorem NormalFormOf.unique (left : NormalFormOf s t) (right : NormalFormOf s u) : t = u := by
  obtain ⟨v,tv,uv⟩ := Reduces.confluent left.1 right.1
  exact (normal_stays tv left.2).trans (normal_stays uv right.2).symm

private theorem quotient_of_reduces (h : Reduces s t) : Quot.mk Beta s = Quot.mk Beta t := by
  induction h with
  | refl => rfl
  | step first _ ih => exact (Quot.sound first).trans ih

/-- Equality modulo beta conversion (in either direction) holds exactly
    when two terms admit finite forward reductions to a common term. -/
theorem churchRosser (s t : Term) :
    Quot.mk Beta s = Quot.mk Beta t ↔ ∃ u, Reduces s u ∧ Reduces t u := by
  let joins (v : Term) := ∃ u, Reduces s u ∧ Reduces v u
  let predicate : Quot Beta → Prop := Quot.lift joins (by
    intro a b ab
    apply propext
    constructor
    · rintro ⟨v,sv,av⟩
      obtain ⟨w,vw,bw⟩ := av.confluent (.step ab (.refl _))
      exact ⟨w,sv.trans vw,bw⟩
    · rintro ⟨v,sv,bv⟩
      exact ⟨v,sv,.step ab bv⟩)
  constructor
  · intro eq
    have start : predicate (Quot.mk Beta s) := ⟨s,.refl _,.refl _⟩
    exact Eq.mp (congrArg predicate eq) start
  · rintro ⟨v,sv,tv⟩
    exact (quotient_of_reduces sv).trans (quotient_of_reduces tv).symm

end S8S10.Term
