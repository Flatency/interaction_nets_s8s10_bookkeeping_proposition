import S8S10.LazyNormalOperand
import S8S10.NestedProjectionSpec

namespace S8S10.PortOrigin.LazyNormalSourceSpec

open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)

/-- The identity is applied to a closed normal operand. Repeated bound
    variables within the operand are allowed. -/
def Known (t : Term) : Prop := ∃ x, t = IdentityBetaRead.source x ∧ x.Closed ∧ x.normal = true

/-- The comparison concerns only still-unclassified live fan pairs.
    No pair can arise on the identity-wrapper family at any placement. -/
def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    t ≠ NestedProjectionMeeting.source → ¬ Known t → Steps (RefStep compareRequests) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → HistoryOracle.locate r p n = none →
    IdentityForkRecognition.locate r p n = none → ThreeUseSourceCompletion.residual r p n = none →
    ForkChainMeeting.locate r p n = none → (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff : NestedProjectionSpec.Outside remaining ↔ Outside remaining := by
  constructor
  · intro all A t k r p n ct aff red other _ pre live reg direct residual chain
    exact all ct aff red other pre live reg direct residual chain
  · intro rest A t k r p n ct aff red other pre live reg direct residual chain
    by_cases known : Known t
    · obtain ⟨x,rfl,closed,normal⟩ := known
      exact ((LazyNormalOperand.prefix_bound closed normal pre).2 p n live).elim
    · exact rest ct aff red other known pre live reg direct residual chain

theorem candidate_answers :
    Answers (ForkChainSpec.PairedAt (NestedProjectionSpec.extend remaining)) compareRequests ↔ Outside remaining :=
  NestedProjectionSpec.candidate_answers.trans outside_iff

def Remaining : Prop :=
  (∀ {A t k r}, t.Closed → (∃ u, t.Beta u) → ¬ ResidualSourceSpec.Discharged A t →
    ¬ NamedSourceObligations.Known (refInit A t) → t ≠ NestedProjectionMeeting.source → ¬ Known t →
    ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
  (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
    t ≠ ThreeUseLocalDomain.source → t ≠ NestedProjectionMeeting.source → ¬ Known t →
    FrontCopyFanRefinement.BoundedCopies allLAPP t)

theorem remaining_iff : NestedProjectionSpec.Remaining ↔ Remaining := by
  constructor
  · rintro ⟨convert,bound⟩
    exact ⟨fun ct red old named projection _ done_ => convert ct red old named projection done_,
      fun ct aff red nf old projection _ => bound ct aff red nf old projection⟩
  · rintro ⟨convert,bound⟩
    constructor
    · intro A t k r ct red old named projection hit
      by_cases known : Known t
      · obtain ⟨x,rfl,closed,normal⟩ := known
        exact LazyNormalOperand.driver_sound closed normal hit
      · exact convert ct red old named projection known hit
    · intro t ct aff red nf old projection
      by_cases known : Known t
      · obtain ⟨x,rfl,closed,normal⟩ := known
        exact LazyNormalOperand.bounded_copies allLAPP closed normal
      · exact bound ct aff red nf old projection known

theorem reference_meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : Outside remaining) :
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend remaining))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (NestedProjectionSpec.extend remaining)))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ Remaining :=
  (NestedProjectionSpec.reference_meets_iff provide (outside_iff.mpr outside)).trans remaining_iff

end S8S10.PortOrigin.LazyNormalSourceSpec
