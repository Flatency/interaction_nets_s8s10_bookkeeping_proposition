import S8S10.AffineCompilation
import S8S10.LambdaConfluence
import S8S10.Schedule

namespace S8S10.Term

private abbrev uses (i : Nat) (t : Term) := (Compiler.lexicalSites i t).length

private theorem uses_var (i j : Nat) : uses i (.var j) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [uses, Compiler.lexicalSites, h]
private theorem uses_lam (i : Nat) (b : Term) : uses i (.lam b) = uses (i+1) b := by
  simp [uses, Compiler.lexicalSites]
private theorem uses_app (i : Nat) (f a : Term) :
    uses i (.app f a) = uses i f + uses i a := by simp [uses, Compiler.lexicalSites]

private def underWeight (c : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => c
  | i+1 => w i

/-- Evaluate syntax with cost `c` for constructors and bound variables, and
    cost `w i` for each occurrence of the free index `i`. -/
private def mass (c : Nat) (w : Nat → Nat) : Term → Nat
  | .var i => w i
  | .lam b => mass c (underWeight c w) b + c
  | .app f a => mass c w f + mass c w a + c

private theorem mass_rename (t : Term) (c : Nat) (w : Nat → Nat) (ρ : Nat → Nat) :
    mass c w (t.rename ρ) = mass c (fun i => w (ρ i)) t := by
  induction t generalizing w ρ with
  | var => rfl
  | lam b ih =>
    simp only [rename,mass,ih]
    have eq : (fun i => underWeight c w (liftRename ρ i)) = underWeight c (fun i => w (ρ i)) := by
      funext i; cases i <;> rfl
    rw [eq]
  | app f a hf ha => simp only [rename,mass,hf,ha]

private theorem mass_substitute (t : Term) (c : Nat) (w : Nat → Nat) (σ : Nat → Term) :
    mass c w (t.substitute σ) = mass c (fun i => mass c w (σ i)) t := by
  induction t generalizing w σ with
  | var => rfl
  | lam b ih =>
    simp only [substitute,mass,ih]
    have eq : (fun i => mass c (underWeight c w) (liftSubst σ i)) =
        underWeight c (fun i => mass c w (σ i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact mass_rename (σ i) c (underWeight c w) Nat.succ
    rw [eq]
  | app f a hf ha => simp only [substitute,mass,hf,ha]

private theorem mass_extra (t : Term) (c i extra : Nat) (w : Nat → Nat) :
    mass c (fun j => w j + if j = i then extra else 0) t =
      mass c w t + uses i t * extra := by
  induction t generalizing w i with
  | var j => by_cases h : j = i <;> simp [mass,uses_var,h]
  | lam b ih =>
    have eq : underWeight c (fun j => w j + if j = i then extra else 0) =
        fun j => underWeight c w j + if j = i+1 then extra else 0 := by
      funext j; cases j <;> simp [underWeight]
    simp only [mass,eq,ih,uses_lam]
    omega
  | app f a hf ha =>
    simp only [mass,hf,ha,uses_app,Nat.add_mul]
    omega

private theorem mass_zero (t : Term) : mass 0 (fun _ => 0) t = 0 := by
  induction t with
  | var => rfl
  | lam b ih =>
    have eq : underWeight 0 (fun _ => 0) = fun _ => 0 := by funext i; cases i <;> rfl
    simp [mass,eq,ih]
  | app f a hf ha => simp [mass,hf,ha]

private theorem uses_mass (t : Term) (i : Nat) :
    mass 0 (fun j => if j = i then 1 else 0) t = uses i t := by
  simpa [mass_zero] using mass_extra t 0 i 1 (fun _ => 0)

private theorem lifted_uses (b : Term) (σ : Nat → Term) :
    uses 0 (b.substitute (liftSubst σ)) = uses 0 b := by
  rw [← uses_mass, mass_substitute, ← uses_mass b 0]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simpa [liftSubst,mass_rename] using mass_zero (σ i)

private theorem affine_rename (t : Term) (ht : t.Affine) (ρ : Nat → Nat) :
    (t.rename ρ).Affine := by
  induction t generalizing ρ with
  | var => trivial
  | lam b ih =>
    refine ⟨ih ht.1 _,?_⟩
    change uses 0 (b.rename (liftRename ρ)) ≤ 1
    rw [← uses_mass,mass_rename]
    have eq : (fun i => if liftRename ρ i = 0 then 1 else 0) =
        fun i => if i = 0 then 1 else 0 := by funext i; cases i <;> rfl
    rw [eq,uses_mass]
    exact ht.2
  | app f a hf ha => exact ⟨hf ht.1 _,ha ht.2 _⟩

private theorem affine_substitute (t : Term) (ht : t.Affine) (σ : Nat → Term)
    (hσ : ∀ i, (σ i).Affine) : (t.substitute σ).Affine := by
  induction t generalizing σ with
  | var i => exact hσ i
  | lam b ih =>
    refine ⟨ih ht.1 _ ?_,by change uses 0 _ ≤ 1; rw [lifted_uses]; exact ht.2⟩
    intro i; cases i with
    | zero => trivial
    | succ i => exact affine_rename _ (hσ i) _
  | app f a hf ha => exact ⟨hf ht.1 _ hσ, ha ht.2 _ hσ⟩

private theorem uses_instantiate (b a : Term) (i : Nat) :
    uses i (b.instantiate a) = uses (i+1) b + uses 0 b * uses i a := by
  rw [← uses_mass,instantiate,mass_substitute]
  have eq : (fun j => mass 0 (fun k => if k = i then 1 else 0)
      (match j with | 0 => a | k+1 => var k)) =
      fun j => (if j = i+1 then 1 else 0) + if j = 0 then uses i a else 0 := by
    funext j
    cases j <;> simp [mass,uses_mass]
  refine (congrArg (fun w => mass 0 w b) eq).trans ?_
  rw [mass_extra,uses_mass]

/-- Each variable, lambda and application contributes one node. -/
def treeSize : Term → Nat
  | .var _ => 1
  | .lam b => b.treeSize + 1
  | .app f a => f.treeSize + a.treeSize + 1

private theorem size_mass (t : Term) : mass 1 (fun _ => 1) t = t.treeSize := by
  induction t with
  | var => rfl
  | lam b ih =>
    have eq : underWeight 1 (fun _ => 1) = fun _ => 1 := by funext i; cases i <;> rfl
    simp [treeSize,mass,eq,ih]
  | app f a hf ha => simp [treeSize,mass,hf,ha]

theorem treeSize_pos (t : Term) : 0 < t.treeSize := by cases t <;> simp [treeSize]

private theorem size_instantiate (b a : Term) :
    (b.instantiate a).treeSize = b.treeSize + uses 0 b * (a.treeSize - 1) := by
  rw [← size_mass,instantiate,mass_substitute]
  have eq : (fun j => mass 1 (fun _ => 1) (match j with | 0 => a | k+1 => var k)) =
      fun j => 1 + if j = 0 then a.treeSize - 1 else 0 := by
    funext j
    cases j with
    | zero => simp [size_mass]; have := treeSize_pos a; omega
    | succ => simp [mass]
  refine (congrArg (fun w => mass 1 w b) eq).trans ?_
  rw [mass_extra,size_mass]

private theorem beta_estimate (step : Beta t u) (h : t.Affine) :
    u.Affine ∧ u.treeSize + 3 ≤ t.treeSize ∧ ∀ i, uses i u ≤ uses i t := by
  induction step with
  | contract b a =>
    have limit : uses 0 b ≤ 1 := h.1.2
    refine ⟨affine_substitute b h.1.1 _ (fun i => ?_),?_,?_⟩
    · cases i with
      | zero => exact h.2
      | succ => trivial
    · rw [size_instantiate]
      have cap := Nat.mul_le_mul_right (a.treeSize - 1) limit
      simp only [Nat.one_mul] at cap
      have := treeSize_pos a
      simp only [treeSize]
      omega
    · intro i
      rw [uses_instantiate,uses_app,uses_lam]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (uses i a) limit) _
  | body step ih =>
    obtain ⟨aff,sz,le⟩ := ih h.1
    exact ⟨⟨aff,Nat.le_trans (le 0) h.2⟩,by simp only [treeSize]; omega, fun i => by
      simpa only [uses_lam] using le (i+1)⟩
  | fn step ih =>
    obtain ⟨aff,sz,le⟩ := ih h.1
    exact ⟨⟨aff,h.2⟩,by simp only [treeSize]; omega, fun i => by
      simp only [uses_app]; exact Nat.add_le_add_right (le i) _⟩
  | arg step ih =>
    obtain ⟨aff,sz,le⟩ := ih h.2
    exact ⟨⟨h.1,aff⟩,by simp only [treeSize]; omega, fun i => by
      simp only [uses_app]; exact Nat.add_le_add_left (le i) _⟩

theorem Beta.affine (step : Beta t u) (h : t.Affine) : u.Affine := (beta_estimate step h).1

/-- Contraction removes a lambda, an application and at least one more node,
    including when a binder discards its argument. -/
theorem Beta.affine_size_drop (step : Beta t u) (h : t.Affine) :
    u.treeSize + 3 ≤ t.treeSize := (beta_estimate step h).2.1

theorem Reduces.affine (steps : Reduces t u) (h : t.Affine) : u.Affine := by
  induction steps with
  | refl => exact h
  | step e _ ih => exact ih (e.affine h)

/-- Uniform bound on the length of every contextual reduction schedule. -/
theorem Affine.beta_steps_bound (h : t.Affine) (steps : Schedule.Steps Beta n t u) :
    u.treeSize + 3*n ≤ t.treeSize := by
  induction steps with
  | nil => simp
  | cons e _ ih =>
    have := ih (e.affine h)
    have := e.affine_size_drop h
    omega

theorem Affine.no_infinite_beta {t : Term} (h : t.Affine) : ¬ Schedule.InfiniteRun Beta t := by
  intro run
  obtain ⟨u,steps⟩ := run.prefixOfLength (t.treeSize + 1)
  have := h.beta_steps_bound steps
  omega

theorem Affine.normalizeFor (h : t.Affine) :
    ∃ nf, normalizeFor ((t.treeSize - 1) / 3) t = some nf := by
  suffices ∀ fuel (s : Term), s.Affine → s.treeSize ≤ 3*fuel + 3 →
      ∃ nf, Term.normalizeFor fuel s = some nf by
    exact this ((t.treeSize - 1) / 3) t h (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro s aff bound
    have normal := (normal_iff_no_beta s).mpr (by
      intro u edge; have := edge.affine_size_drop aff; have := treeSize_pos u; omega)
    exact ⟨s,by simp [Term.normalizeFor,normal]⟩
  | succ fuel ih =>
    intro s aff bound
    cases hit : s.nextBeta with
    | none => exact ⟨s,by simp [Term.normalizeFor,hit]⟩
    | some u =>
      have edge := nextBeta_sound hit
      obtain ⟨nf,ok⟩ := ih u (edge.affine aff) (by have := edge.affine_size_drop aff; omega)
      exact ⟨nf,by simpa [Term.normalizeFor,hit] using ok⟩

theorem Affine.exists_normalForm {t : Term} (h : t.Affine) : ∃ nf, t.NormalFormOf nf ∧ nf.Affine := by
  obtain ⟨nf,hit⟩ := h.normalizeFor
  have normal := normalizeFor_sound hit
  exact ⟨nf,normal,normal.1.affine h⟩

/-- All maximal source schedules return the reference normal form within
    the same linear budget. Their actual lengths may differ under erasure. -/
theorem Affine.maximal_beta {t nf : Term} (aff : t.Affine) (normal : t.NormalFormOf nf)
    (run : Schedule.MaximalRun Beta t outcome) :
    ∃ n, outcome = some (n,nf) ∧ n ≤ (t.treeSize-1)/3 := by
  cases run with
  | infinite diverges => exact False.elim (aff.no_infinite_beta diverges)
  | finite steps terminal =>
    have reduces {a b : Term} {k} (p : Schedule.Steps Beta k a b) : a.Reduces b := by
      induction p with
      | nil => exact .refl _
      | cons edge _ ih => exact .step edge ih
    have same := normal.unique ⟨reduces steps,(normal_iff_no_beta _).mpr terminal⟩
    have bound := aff.beta_steps_bound steps
    have positive := treeSize_pos nf
    subst_vars
    exact ⟨_,rfl,by omega⟩

end S8S10.Term
