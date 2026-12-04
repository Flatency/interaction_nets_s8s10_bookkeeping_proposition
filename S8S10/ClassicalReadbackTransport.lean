import S8S10.LampingNormalEndpoint
import Lamping.Lamping.RootObservationCoverage

namespace S8S10.PortOrigin.ClassicalReadbackTransport

open Lamping
open AddressLampingPaths (Shape)
open LampingProjection (encode)

variable {B C : Type} [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames C]

/-- Every observation of the reference root can be made at the translated root at the
same address. A variable observation includes its unique de Bruijn binding index. -/
def Transfers (reference : AG.ActualNet B) (referenceRoot : B)
    (translated : AG.ActualNet C) (root : C) : Prop :=
  ∀ p shape, Shape reference referenceRoot p shape → Shape translated root p shape

/-- A boundary-fixing AG isomorphism transports the actual root accesses and their
binding suffixes. `Transfers` also applies between different boundary types. -/
theorem transfers_of_iso {source target : AG.ActualNet B} (root : B)
    (same : Lamping.Graph.NetIso source.net target.net) : Transfers source root target root := by
  intro p shape
  rintro ⟨access, word, observed⟩
  exact ⟨⟨_, same.rootAccess access.property⟩, (same.accessWord access.val).trans word,
    same.observes observed⟩

/-- Flatency's coverage theorem derives full matching on the translated graph from
forward observations and its `RootInputs` invariant, including the reverse coverage. -/
theorem transfers_iff_matches {reference : AG.ActualNet B} {translated : AG.ActualNet C}
    {referenceRoot : B} {root : C} {term : Lambda.Term}
    (matching : AG.Matches reference.net referenceRoot term)
    (inputs : AG.RootInputs translated.net root) :
    Transfers reference referenceRoot translated root ↔ AG.Matches translated.net root term := by
  constructor
  · intro transfer
    apply inputs.matches_of_observation_coverage
    intro position
    obtain ⟨access, word, node, found, observed⟩ := AG.Matches.observation reference.net matching position
    obtain ⟨other, atWord, atNode⟩ := transfer position.val (AG.syntaxShape node)
      ⟨access, word, observed⟩
    exact ⟨other, atWord, node, found, atNode⟩
  · intro translatedMatch p shape observed
    exact (AddressLampingPaths.shape_iff translatedMatch).mpr
      ((AddressLampingPaths.shape_iff matching).mp observed)

/-- A reachable root-normal reference graph certifies both runs of a supplied
executable translation. The translated net computes the answer from its own wires.
The source normal form and the fuel for that computation follow from the premises. -/
theorem terminal_readback_iff {t : Term} (closed : t.Closed)
    {reference : LampingReferenceFactor.GraphFor t} (endpoint : LampingNormalEndpoint.Endpoint t reference)
    [DecidableEq C] (translated : AG.Readback.ExecutableNet C) (root : C)
    (inputs : AG.RootInputs translated.graph.net root) (transparent : AG.Transparency translated.graph.net root) :
    Transfers reference (.inl ()) translated.graph root ↔
      ∃ (domain : AG.Readback.ReadbackDomain translated.graph.net root) (v : Term),
        t.NormalFormOf v ∧ translated.readback root domain = encode v ∧
        ∃ fuel, translated.runFuel root fuel = .done (encode v) := by
  constructor
  · intro transfer
    obtain ⟨v, normal, matching⟩ := endpoint.matches closed
    have physicalMatch := (transfers_iff_matches matching inputs).mp transfer
    let domain : AG.Readback.ReadbackDomain translated.graph.net root :=
      ⟨inputs, transparent, encode v, physicalMatch⟩
    refine ⟨domain, v, normal, translated.readback_eq_of_matches root domain physicalMatch, ?_⟩
    letI := translated.nodeEquality
    letI := translated.wireEquality
    exact AG.Readback.readbackFuel_terminates physicalMatch inputs transparent
  · rintro ⟨domain, v, normal, result, _⟩
    obtain ⟨term, matching⟩ := domain.2.2
    have same := (translated.readback_eq_of_matches root domain matching).symm.trans result
    exact (transfers_iff_matches ((endpoint.matches_iff closed).mpr normal) inputs).mpr (same ▸ matching)

end S8S10.PortOrigin.ClassicalReadbackTransport
