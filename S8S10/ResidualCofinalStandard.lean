import S8S10.CompleteIntervalObservation
import S8S10.CofinalLampingStandard
import S8S10.SourceNormalAcceptance
import S8S10.CompleteObservationLimits

namespace S8S10.PortOrigin.ResidualCofinalStandard

open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract)
open OneTraceReference (Samples HasHalt)
open ReachableSourceReference (ExpansionClosed Represents closedInputs)
open ResidualRequestReadback (observation)

/-- Only reducible non-affine inputs can still require the nonhalting audit.
    A stage contains events from competing finite schedules. It need not be
    a prefix of any particular backend schedule. -/
def Remaining (D : Reports) : Prop := ∀ A t (ct : t.Closed),
  ¬ t.Affine → (∃ u, t.Beta u) → ¬ HasHalt D A t →
    CompleteKeyHorizons.Pass D A t (CompleteKeyHorizons.stagesFor D A ct)

theorem remaining_iff (D : Reports) : CofinalLampingStandard.WithoutHaltChecks D ↔ Remaining D := by
  constructor
  · intro all_ A t ct _ _ no
    exact all_ A t ct no
  · intro some_ A t ct no
    obtain ⟨nonaff,step⟩ := SourceNormalAcceptance.remaining D A ct no
    exact some_ A t ct nonaff step no

/-- Exact test for this observer. Neither adequacy of the observer nor
    existence of a covering source report is asserted by the equivalence. -/
theorem reference (D : Reports) :
    Contract D observation ↔ Samples D observation ∧ Remaining D ∧ ExpansionClosed (reader D) := by
  rw [CofinalLampingStandard.reference,remaining_iff]
  exact ⟨fun ⟨s,w,_,e⟩ => ⟨s,w,e⟩, fun ⟨s,w,e⟩ => ⟨s,w,CompleteIntervalObservation.stable D,e⟩⟩

theorem implementation {B : Implementation L M} {I : Interpretation L M} {phys : Observer L M}
    (rep : Represents (reader D) closedInputs o) :
    MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F observation ↔
      (Samples D observation ∧ Remaining D ∧ ExpansionClosed (reader D)) ∧
      SourceTableProblem.Work (reader D) B F ∧ ∃ sim : Refinement o B phys observation,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  rw [CompleteKeySpecification.implementation_iff rep,reference]

end S8S10.PortOrigin.ResidualCofinalStandard
