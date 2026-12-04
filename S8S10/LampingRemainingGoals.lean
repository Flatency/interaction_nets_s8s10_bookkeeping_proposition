import S8S10.RetainedAddressCriterion
import S8S10.FrozenExpansionTransfer

namespace S8S10.PortOrigin.LampingRemainingGoals

open CompleteKeyReference (Reports reader)
open ReachableSourceReference (Represents closedInputs FrozenHalt)
open LampingPublicCriterion (TerminalGraph retained)
open RetainedAddressCriterion (reading Certifies)
open LampingReportAgreement (StableBindings)

/-- Backwards closure under the source standard step on the still uncovered
    inputs. The excluded terms already have a native conservative halt for
    every source reader, including the given one. -/
abbrev RemainingExpansion (R : SourceTableSemantics.Reader) := ∀ {t u : Term},
  t.Closed → (¬ ∃ n, FrozenExpansionTransfer.Covered t n) → t.nextBeta = some u →
    FrozenHalt R u → FrozenHalt R t

/-- Fix the source reports and the visible terminal decoder before asking
    for a reference oracle. Each accepted whole-net halt must certify the
    upstream normal form under every application placement. -/
theorem reference_iff (D : Reports) (expose : TerminalGraph → V) (decode : V → AddressReadback.Query) :
    let R := reader D
    let obs := (reading decode).observe (expose ∘ retained)
    (∃ o, Represents R closedInputs o ∧ ReferenceAdequate (SourceTableReference.paired R) o obs) ↔
      StableBindings R closedInputs ∧ Certifies D expose decode ∧ RemainingExpansion R := by
  dsimp only
  rw [CompleteKeySpecification.specification,RetainedAddressCriterion.fixed_contract_iff,
    FrozenExpansionTransfer.expansion_iff]

/-- The source/graph proof obligations, paid physical work, and structural
    simulation are equivalent to the existing BK acceptance predicate for
    this implementation and this same bound. The oracle is existential on
    both sides; no pairing for a current redex is supplied. -/
theorem candidate_iff (D : Reports) (expose : TerminalGraph → V) (decode : V → AddressReadback.Query)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let R := reader D
    let obs := (reading decode).observe (expose ∘ retained)
    (∃ o, Represents R closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) ↔
      (StableBindings R closedInputs ∧ Certifies D expose decode ∧ RemainingExpansion R) ∧
      SourceTableProblem.Work R B F ∧ ∃ o, Represents R closedInputs o ∧ ∃ sim : Refinement o B phys obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  dsimp only
  constructor
  · rintro ⟨o,rep,accepted⟩
    obtain ⟨spec,work,sim⟩ := (CompleteKeySpecification.implementation_iff rep).mp accepted
    exact ⟨(reference_iff D expose decode).mp ⟨o,rep,(CompleteKeySpecification.for_oracle rep).mpr spec⟩,
      work,o,rep,sim⟩
  · rintro ⟨source,work,o,rep,sim⟩
    have spec := (CompleteKeySpecification.specification D _).mp ((reference_iff D expose decode).mpr source)
    exact ⟨o,rep,(CompleteKeySpecification.implementation_iff rep).mpr ⟨spec,work,sim⟩⟩

end S8S10.PortOrigin.LampingRemainingGoals
