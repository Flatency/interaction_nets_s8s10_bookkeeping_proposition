import S8S10.Translation

namespace S8S10.Term

theorem rename_compose (t : Term) (ρ τ : Nat → Nat) :
    (t.rename ρ).rename τ = t.rename (fun i => τ (ρ i)) := by
  induction t generalizing ρ τ with
  | var => rfl
  | lam b ih =>
    apply congrArg lam
    rw [ih]
    apply congrArg (fun θ => b.rename θ)
    funext i
    cases i <;> rfl
  | app f a hf ha => simp [rename,hf,ha]

theorem substitute_after_rename (t : Term) (ρ : Nat → Nat) (σ : Nat → Term) :
    (t.rename ρ).substitute σ = t.substitute (fun i => σ (ρ i)) := by
  induction t generalizing ρ σ with
  | var => rfl
  | lam b ih =>
    apply congrArg lam
    rw [ih]
    apply congrArg (fun θ => b.substitute θ)
    funext i
    cases i <;> rfl
  | app f a hf ha => simp [rename,substitute,hf,ha]

theorem rename_after_substitute (t : Term) (σ : Nat → Term) (ρ : Nat → Nat) :
    (t.substitute σ).rename ρ = t.substitute (fun i => (σ i).rename ρ) := by
  induction t generalizing σ ρ with
  | var => rfl
  | lam b ih =>
    apply congrArg lam
    rw [ih]
    apply congrArg (fun θ => b.substitute θ)
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSubst,rename_compose]; rfl
  | app f a hf ha => simp [rename,substitute,hf,ha]

theorem substitute_compose (t : Term) (σ τ : Nat → Term) :
    (t.substitute σ).substitute τ = t.substitute (fun i => (σ i).substitute τ) := by
  induction t generalizing σ τ with
  | var => rfl
  | lam b ih =>
    apply congrArg lam
    rw [ih]
    apply congrArg (fun θ => b.substitute θ)
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSubst,substitute_after_rename,rename_after_substitute]
  | app f a hf ha => simp [substitute,hf,ha]

theorem substitute_var (t : Term) : t.substitute var = t := by
  induction t with
  | var => rfl
  | lam b ih =>
    have eq : liftSubst var = var := by funext i; cases i <;> rfl
    simp [substitute,eq,ih]
  | app f a hf ha => simp [substitute,hf,ha]

/-- Renaming commutes with contraction, including under all enclosing binders. -/
theorem rename_instantiate (b a : Term) (ρ : Nat → Nat) :
    (b.instantiate a).rename ρ = (b.rename (liftRename ρ)).instantiate (a.rename ρ) := by
  unfold instantiate
  rw [rename_after_substitute,substitute_after_rename]
  apply congrArg (fun σ => b.substitute σ)
  funext i
  cases i <;> rfl

/-- Substitute into the contractum, or into the body and actual before contraction. -/
theorem substitute_instantiate (b a : Term) (σ : Nat → Term) :
    (b.instantiate a).substitute σ = (b.substitute (liftSubst σ)).instantiate (a.substitute σ) := by
  unfold instantiate
  rw [substitute_compose,substitute_compose]
  apply congrArg (fun τ => b.substitute τ)
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftSubst,substitute,substitute_after_rename]
    exact (substitute_var _).symm

end S8S10.Term
