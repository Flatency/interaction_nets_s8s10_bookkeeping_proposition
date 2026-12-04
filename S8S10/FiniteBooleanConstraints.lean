import Std

namespace S8S10.FiniteBooleanConstraints

/-- Every finite list of questions occurs together in some finite batch. -/
structure Batches (Q : Type) where
  atDepth : Nat → List Q
  covers : ∀ q, ∃ n, ∀ m ≥ n, q ∈ atDepth m

theorem Batches.together (qs : Batches Q) (xs : List Q) :
    ∃ n, ∀ m ≥ n, ∀ q ∈ xs, q ∈ qs.atDepth m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons q xs ih =>
    obtain ⟨i,head⟩ := qs.covers q
    obtain ⟨j,tail⟩ := ih
    refine ⟨max i j,fun m hm x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head m (by omega)
    · exact tail m (by omega) x mem

variable {Q C : Type}

def Satisfies (holds : C → (Q → Bool) → Prop) (suite : List C) (f : Q → Bool) : Prop :=
  ∀ c ∈ suite, holds c f

private def Agrees (f : Q → Bool) (fixed : List (Q × Bool)) : Prop := ∀ q d, (q,d) ∈ fixed → f q = d

private def Extendible (holds : C → (Q → Bool) → Prop) (fixed : List (Q × Bool)) : Prop :=
  ∀ suite, ∃ f, Satisfies holds suite f ∧ Agrees f fixed

/-- If both assignments destroyed finite satisfiability, the union of
    their two finite witnesses would already refute the current commitments. -/
private theorem extend_one (ok : Extendible holds fixed) (q : Q) :
    ∃ d, Extendible holds ((q,d) :: fixed) := by
  classical
  apply Classical.byContradiction
  intro neither
  have bad (d : Bool) : ∃ suite, ¬ ∃ f, Satisfies holds suite f ∧ Agrees f ((q,d) :: fixed) :=
    Classical.not_forall.mp (fun h => neither ⟨d,h⟩)
  obtain ⟨no,hno⟩ := bad false
  obtain ⟨yes,hyes⟩ := bad true
  obtain ⟨f,sat,agree⟩ := ok (no ++ yes)
  have added : Agrees f ((q,f q) :: fixed) := by
    intro x d mem
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq; rfl
    · exact agree x d rest
  cases bit : f q with
  | false => exact hno ⟨f,fun c h => sat c (List.mem_append_left _ h),bit ▸ added⟩
  | true => exact hyes ⟨f,fun c h => sat c (List.mem_append_right _ h),bit ▸ added⟩

private theorem extend_batch (ok : Extendible holds fixed) (xs : List Q) :
    ∃ next, Extendible holds next ∧ fixed ⊆ next ∧ ∀ q ∈ xs, ∃ d, (q,d) ∈ next := by
  induction xs generalizing fixed with
  | nil => exact ⟨fixed,ok,fun _ h => h,by simp⟩
  | cons q xs ih =>
    obtain ⟨d,one⟩ := extend_one ok q
    obtain ⟨p,valid,inc,all⟩ := ih one
    exact ⟨p,valid,fun _ h => inc (List.mem_cons_of_mem _ h),fun x h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨d,inc List.mem_cons_self⟩
      · exact all x h⟩

/-- Countable Boolean compactness for predicates with finite support.
    The collection of requirements may be uncountable and none of its
    semantic predicates needs to be decidable. -/
theorem compact (qs : Batches Q) (holds : C → (Q → Bool) → Prop)
    (support : ∀ c, ∃ xs : List Q, ∀ f g, (∀ q ∈ xs, f q = g q) → holds c f → holds c g) :
    (∃ f, ∀ c, holds c f) ↔ ∀ suite, ∃ f, Satisfies holds suite f := by
  classical
  constructor
  · rintro ⟨f,all⟩ suite
    exact ⟨f,fun c _ => all c⟩
  · intro finite
    have empty : Extendible holds [] := fun cs => (finite cs).imp fun _ h => ⟨h,by simp [Agrees]⟩
    let nodes : Nat → {p : List (Q × Bool) // Extendible holds p} := fun n =>
      Nat.rec ⟨[],empty⟩ (fun k p =>
        ⟨(extend_batch p.property (qs.atDepth k)).choose,(extend_batch p.property (qs.atDepth k)).choose_spec.1⟩) n
    have grows (n : Nat) : (nodes n).val ⊆ (nodes (n+1)).val :=
      (extend_batch (nodes n).property (qs.atDepth n)).choose_spec.2.1
    have later {i j : Nat} (le : i ≤ j) : (nodes i).val ⊆ (nodes j).val := by
      induction le with
      | refl => exact fun _ h => h
      | step _ ih => exact fun _ h => grows _ (ih h)
    let answer (q : Q) := decide (∃ n, (q,true) ∈ (nodes n).val)
    have stable {n : Nat} {q : Q} {d : Bool} (mem : (q,d) ∈ (nodes n).val) : answer q = d := by
      cases d with
      | true => exact decide_eq_true ⟨n,mem⟩
      | false =>
        apply decide_eq_false
        rintro ⟨k,other⟩
        obtain ⟨f,_,agree⟩ := (nodes (max n k)).property []
        exact Bool.noConfusion ((agree q false (later (Nat.le_max_left ..) mem)).symm.trans
          (agree q true (later (Nat.le_max_right ..) other)))
    refine ⟨answer,fun c => ?_⟩
    obtain ⟨xs,transfer⟩ := support c
    obtain ⟨k,cover⟩ := qs.together xs
    obtain ⟨f,sat,agree⟩ := (nodes (k+1)).property [c]
    refine transfer f answer ?_ (sat c List.mem_cons_self)
    intro q mem
    obtain ⟨d,fixed⟩ := (extend_batch (nodes k).property (qs.atDepth k)).choose_spec.2.2 q (cover k (by omega) q mem)
    exact (agree q d fixed).trans (stable (n := k+1) fixed).symm

/-- A finite table lists the questions answered true; all others default
    to false. Only answers on a finite suite's support affect that suite. -/
noncomputable def table (yes : List Q) (q : Q) : Bool := by
  classical
  exact decide (q ∈ yes)

theorem compact_tables (qs : Batches Q) (holds : C → (Q → Bool) → Prop)
    (support : ∀ c, ∃ xs : List Q, ∀ f g, (∀ q ∈ xs, f q = g q) → holds c f → holds c g) :
    (∃ f, ∀ c, holds c f) ↔ ∀ suite, ∃ yes, Satisfies holds suite (table yes) := by
  classical
  constructor
  · rintro ⟨f,all⟩ suite
    let xs := suite.flatMap fun c => (support c).choose
    refine ⟨xs.filter f,fun c mem => (support c).choose_spec f _ (fun q inside => ?_) (all c)⟩
    have present : q ∈ xs := List.mem_flatMap.mpr ⟨c,mem,inside⟩
    simp [table,List.mem_filter,present]
  · intro finite
    apply (compact qs holds support).mpr
    intro suite
    obtain ⟨yes,h⟩ := finite suite
    exact ⟨table yes,h⟩

end S8S10.FiniteBooleanConstraints
