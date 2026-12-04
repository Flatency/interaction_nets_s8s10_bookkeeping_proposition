import S8S10.VariablePortReference

namespace S8S10.PortOrigin.SurvivingMarkedWires

open Source (Addr)
open Development (Mark Marked Image)
open FiniteSourceHistory (Reach step initial)
open SourceMarkWords (Word words code Free)

abbrev Env := Nat → Option Mark
def extend (b : Mark) (e : Env) : Env
  | 0 => some b
  | k+1 => e k

/-- A variable and its lexical owner, with a stack for enclosing lambdas. -/
def Wire (e : Env) : Marked → Mark → Mark → Prop
  | .var m k,x,b => m = x ∧ e k = some b
  | .lam m s,x,b => Wire (extend m e) s x b
  | .app _ f a,x,b => Wire e f x b ∨ Wire e a x b

theorem Wire.mem (edge : Wire e s x b) : code x ∈ words s := by
  induction s generalizing e with
  | var m k => obtain ⟨rfl,_⟩ := edge; simp [words]
  | lam m s ih => exact .tail _ (ih edge)
  | app m f a hf ha => exact .tail _ (List.mem_append.mpr (edge.imp (fun h => hf h) (fun h => ha h)))

/-- No current word is a proper prefix of the protected occurrence. -/
def Safe (xs : List Word) (w : Word) : Prop :=
  ∀ v ∈ xs, ∀ z : Word, z ≠ [] → v ++ z ≠ w

theorem Safe.restrict (h : Safe xs w) (sub : ∀ y ∈ ys, y ∈ xs) : Safe ys w :=
  fun y hy => h y (sub _ hy)

theorem safe_here (free : Free xs) (live : w ∈ xs) : Safe xs w := by
  intro v hv z nz eq
  have same := SourceMarkWords.comparable_eq free hv live (show v <+: w from ⟨z,eq⟩)
  subst v
  exact nz (by simpa using eq)

theorem Safe.advance (h : Safe (words s) w) (fire : step s cut = some u) (free : Free (words s)) :
    Safe (words u) w := by
  intro v hv tail ne eq
  obtain ⟨a,ha,extra,rfl⟩ := (SourceMarkWords.step_expansion fire free).ancestor hv
  exact h a ha (extra ++ tail) (by simp [ne]) (by simpa [List.append_assoc] using eq)

private theorem subst_back (s : Marked) (safe : Safe (words s) (code x)) (e d : Env) (σ : Nat → Image)
    (indices : ∀ k j, σ k = .index j → d j = e k) :
    Wire d (s.subst σ) x b → Wire e s x b := by
  induction s generalizing σ e d with
  | var m k =>
    cases val : σ k with
    | index j =>
      simp [Marked.subst,val,Wire,indices k j val]
    | actual a =>
      intro edge
      have member := Wire.mem edge
      change code x ∈ words (match σ k with | .index j => .var m j | .actual obj => obj.push (code m)) at member
      rw [val,SourceMarkWords.words_push,List.mem_map] at member
      obtain ⟨tail,mem,eq⟩ := member
      exact False.elim (safe (code m) (by simp [words]) tail (SourceMarkWords.words_nonempty a _ mem) eq)
  | lam m s ih =>
    apply ih (safe.restrict (fun _ h => .tail _ h)) (extend m e) (extend m d) (Development.liftImage σ)
    intro k j h
    cases k with
    | zero => cases h; rfl
    | succ k => cases val : σ k with
      | index n => simp [Development.liftImage,val] at h; cases h; exact indices k n val
      | actual a => simp [Development.liftImage,val] at h
  | app m f a hf ha =>
    exact Or.imp (hf (safe.restrict (by simp [words]; grind)) e d σ indices)
      (ha (safe.restrict (by simp [words]; grind)) e d σ indices)

theorem step_back (fire : step s cut = some u) (safe : Safe (words s) (code x)) :
    Wire e u x b → Wire e s x b := by
  induction cut generalizing s u e with
  | nil =>
    cases s with
    | var | lam => cases fire
    | app m f a =>
      cases f with
      | var | app => cases fire
      | lam l body =>
        cases fire
        intro edge
        apply Or.inl
        exact subst_back body (safe.restrict (by simp [words]; grind)) (extend l e) e
          (fun k => match k with | 0 => .actual a | j+1 => .index j)
          (fun k j h => by cases k <;> cases h; rfl) edge
  | cons dir cut ih =>
    cases s with
    | var => cases dir <;> cases fire
    | lam m s =>
      cases dir <;> try contradiction
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at fire
      obtain ⟨v,take,rfl⟩ := fire
      exact ih (s := s) (u := v) (e := extend m e) take (safe.restrict (fun _ h => .tail _ h))
    | app m f a =>
      cases dir with
      | body => cases f <;> cases fire
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at fire
        obtain ⟨v,take,rfl⟩ := fire
        exact Or.imp (ih take (safe.restrict (by simp [words]; grind))) id
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at fire
        obtain ⟨v,take,rfl⟩ := fire
        exact Or.imp id (ih take (safe.restrict (by simp [words]; grind)))

/-- Any endpoint binding carried by a protected word was already present.
    Intermediate duplications, erasure and arbitrary moves are permitted. -/
theorem reach_back (r : Reach s u) (free : Free (words s)) (safe : Safe (words s) (code x)) :
    Wire e u x b → Wire e s x b := by
  induction r with
  | refl => exact id
  | cons fire _ ih =>
    exact fun edge => step_back fire safe
      (ih ((SourceMarkWords.step_expansion fire free).free free) (safe.advance fire free) edge)

end S8S10.PortOrigin.SurvivingMarkedWires
