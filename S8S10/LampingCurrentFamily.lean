import S8S10.LampingSourceCopies
import Lamping.Lambda.LabelFamilyDegreeEquivalence

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open Lambda.Labelled

/-- Replay the source addresses once. A failed replay or a query away from
    a redex yields no answer. All comparisons use one initial labelling. -/
def familyAt (src : Lambda.Term) (steps : List Lambda.Path) (p : Lambda.Path) :
    Option (List Lambda.Path) := do
  let current ← (initLabels src).replay steps
  let degree ← current.degreeAt p
  return (Lambda.redexPositions current.erase).filter (fun q => current.degreeAt q == some degree)

/-- On every legal finite prefix the query returns the full historical
    family at the selected current redex, including newly created redexes. -/
theorem familyAt_spec (past : Lambda.ParallelHistory src mid) (r : Lambda.RedexOcc mid) :
    ∃ members, familyAt src past.derivation.paths r.val = some members ∧
      (∀ p ∈ members, p ∈ Lambda.redexPositions mid) ∧
      ∀ s : Lambda.RedexOcc mid, s.val ∈ members ↔
        Lambda.FamilyEq ⟨mid,past,r⟩ ⟨mid,past,s⟩ := by
  let original := initLabels src
  have erased : original.erase = src := erase_initLabels _
  obtain ⟨current,labels,atMid⟩ := lift_history past.derivation.valid original erased
  subst mid
  obtain ⟨d,found⟩ := degreeAt_exists current r
  have replay : (initLabels src).replay past.derivation.paths = some current := labels.replay
  refine ⟨(Lambda.redexPositions current.erase).filter (fun q => current.degreeAt q == some d),
    by simp [familyAt,replay,found],?_,?_⟩
  · intro p mem
    exact (List.mem_filter.mp mem).1
  · intro s
    have family := family_iff_degree_of_erase
      (⟨current.erase,past,r⟩ : Lambda.RedexWithHistory src) ⟨current.erase,past,s⟩
      original (init_is_INIT _) erased
    change _ ↔ degreeAlong original past.derivation.paths r.val =
      degreeAlong original past.derivation.paths s.val at family
    rw [degreeAlong_witness labels,degreeAlong_witness labels,found] at family
    rw [family,List.mem_filter]
    simp only [(Lambda.mem_redexPositions _ _).mpr s.property,true_and,beq_iff_eq]
    exact eq_comm

theorem whole_of_familyAt (past : Lambda.ParallelHistory src mid) (r : Lambda.RedexOcc mid)
    (computed : familyAt src past.derivation.paths r.val = some members)
    (step : Lambda.ParallelStep members mid dst) : Lambda.CompleteFamilyStep past step := by
  obtain ⟨_,answer,valid,same⟩ := familyAt_spec past r
  cases Option.some.inj (answer.symm.trans computed)
  exact ⟨fun p mem => (Lambda.mem_redexPositions _ _).mp (valid p mem),r,(same r).mpr (.refl _),same⟩

/-- A complete prior family history suffices for physical exposure. The
    caller specifies only the current redex, with no initial ancestor. -/
theorem realize_current (closed : Lambda.Closed src) (past : Lambda.ParallelHistory src mid)
    (legal : Lambda.CompleteDerivation past) (r : Lambda.RedexOcc mid) :
    ∃ members before after_, familyAt src past.derivation.paths r.val = some members ∧
      FamilyAccess src mid (Lambda.Marked.mark members mid).dev.erase members before after_ := by
  obtain ⟨members,answer,_,_⟩ := familyAt_spec past r
  let step := developSelection members mid
  obtain ⟨before,after_,stage⟩ := realize_stage closed past legal step (whole_of_familyAt past r answer step)
  exact ⟨members,before,after_,answer,stage⟩

end S8S10.PortOrigin.LampingProjection
