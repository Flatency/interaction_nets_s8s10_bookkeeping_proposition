import S8S10.PortOrigin

namespace S8S10.PortOrigin.BindingChoice

variable {α : Type u}

/-- A cell carries a binding precisely when it returned at least one witness. -/
def binding (q : Bool → Bool → Option (List α)) (i j : Bool) : Prop :=
  (q i j).any (fun ws => !ws.isEmpty) = true

private instance (q : Bool → Bool → Option (List α)) (choice : Bool) :
    Decidable (PreservesBinding (binding q) choice) := by
  unfold PreservesBinding binding
  infer_instance

/-- Inspect all four probe results, then select the unique native patch whose
    auxiliary routes agree with the occupied cells. -/
def select (q : Bool → Bool → Option (List α)) : Option Bool :=
  if ∀ i j, (q i j).isSome = true then
    match decide (PreservesBinding (binding q) true),
        decide (PreservesBinding (binding q) false) with
    | true, false => some true
    | false, true => some false
    | _, _ => none
  else none

theorem select_eq_some_iff (q : Bool → Bool → Option (List α)) (choice : Bool) :
    select q = some choice ↔ (∀ i j, (q i j).isSome = true) ∧
      (∀ c, PreservesBinding (binding q) c ↔ c = choice) := by
  by_cases complete : ∀ i j, (q i j).isSome = true
  · cases choice <;> by_cases ann : PreservesBinding (binding q) true <;>
      by_cases comm : PreservesBinding (binding q) false <;>
      simp [select, complete, Bool.forall_bool, ann, comm]
  · rw [select, if_neg complete]
    constructor
    · intro h
      cases h
    · intro h
      exact (complete h.1).elim

/-- The selector inspects support. The cardinalities of the nonempty
    cells can vary from branch to branch. -/
theorem select_by_occupancy {q : Bool → Bool → Option (List α)} (d : Bool)
    (total : ∀ i j, (q i j).isSome = true)
    (occupancy : ∀ i j, binding q i j ↔ Patch.supports d i j = true) :
    select q = some d := by
  apply (select_eq_some_iff ..).mpr
  refine ⟨total,?_⟩
  intro c
  constructor
  · intro fits
    have off := (fits false true).trans (occupancy false true)
    cases c <;> cases d <;> simp_all [Patch.supports_ann,Patch.supports_comm]
  · rintro rfl i j
    exact (occupancy i j).symm

end S8S10.PortOrigin.BindingChoice
