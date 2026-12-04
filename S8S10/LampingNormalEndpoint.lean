import Lamping.Lamping.ReachableNormalForms
import S8S10.LampingReferenceFactor
import S8S10.RetainedAddressCriterion

namespace S8S10.PortOrigin.LampingNormalEndpoint

open Lamping
open LampingReferenceFactor (GraphFor initial input)
open LampingProjection (encode)
open AddressReadback (Query)
open AddressLampingPaths (Shape Covered Certificate)
open CompleteKeyReference (Reports)
open LampingPublicCriterion (TerminalGraph retained accepted)
open VisibleTerminalReference (Halt)
open RetainedAddressCriterion (Certifies)

/-- A reachable AG graph whose root represents beta-normal syntax. Control work
    elsewhere in the graph may still be enabled. -/
def Endpoint (t : Term) (g : GraphFor t) : Prop :=
  AG.GraphReachable (initial t) g ∧ AddressLampingPaths.Normal g (.inl ())

/-- Flatency reflects whole-graph termination at the supplied endpoint,
    for any finite schedule and without a source normalization premise. -/
theorem of_graphNormal (ct : t.Closed) {g : GraphFor t}
    (reached : AG.GraphReachable (initial t) g) (stopped : AG.GraphNormal g) : Endpoint t g := by
  have closed : Lambda.Closed (input t) := by
    simpa only [input, Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨u, _, _, matching, normal⟩ := AG.initial_reachable_normal_form _ closed g reached stopped
  refine ⟨reached, (AddressLampingPaths.normal_iff matching).mpr ?_⟩
  intro redex
  obtain ⟨v, step⟩ := redex.contract_exists
  exact normal ⟨v, step.beta⟩

theorem Endpoint.matches (e : Endpoint t g) (ct : t.Closed) :
    ∃ v, t.NormalFormOf v ∧ AG.Matches g.net (.inl ()) (encode v) := by
  obtain ⟨schemas, trace⟩ := e.1
  obtain ⟨_, _, u, _, _, _, _, source, matching, _⟩ := LampingProjection.project ct g trace
  exact ⟨u.erase, ⟨source, (LampingProjection.betaNF_encode _).mp ((AddressLampingPaths.normal_iff matching).mp e.2)⟩, matching⟩

theorem Endpoint.matches_iff (e : Endpoint t g) (ct : t.Closed) :
    AG.Matches g.net (.inl ()) (encode v) ↔ t.NormalFormOf v := by
  obtain ⟨u, nf, matching⟩ := e.matches ct
  exact ⟨fun other => LampingProjection.encode_injective (matching.unique other) ▸ nf,
    fun other => nf.unique other ▸ matching⟩

theorem exists_iff (ct : t.Closed) : (∃ g, Endpoint t g) ↔ ∃ v, t.NormalFormOf v := by
  constructor
  · rintro ⟨g, endpoint⟩
    obtain ⟨v, nf, _⟩ := endpoint.matches ct
    exact ⟨v, nf⟩
  · rintro ⟨v, nf⟩
    obtain ⟨g, schemas, trace, matching⟩ := LampingTerminalPaths.matching_result ct nf
    exact ⟨g, ⟨schemas, trace⟩, (AddressLampingPaths.normal_iff matching).mpr
      ((LampingProjection.betaNF_encode v).mpr nf.2)⟩

/-- A fixed retained-graph decoder may be checked on *any* independently
    obtained endpoint of this input, even if its certificate used another trace. -/
theorem Endpoint.certificate_iff (e : Endpoint t g) (ct : t.Closed) :
    Certificate t ask ↔ Covered ask g (.inl ()) := by
  obtain ⟨v, nf, matching⟩ := e.matches ct
  rw [AddressLampingPaths.certificate_iff ct, AddressLampingPaths.covered_iff matching]
  constructor
  · rintro ⟨w, fits, source⟩
    exact source.unique nf ▸ fits
  · exact fun fits => ⟨v, fits, nf⟩

theorem certificate_iff_covered (ct : t.Closed) {g : GraphFor t}
    (reached : AG.GraphReachable (initial t) g) (stopped : AG.GraphNormal g) :
    Certificate t ask ↔ Covered ask g (.inl ()) :=
  (of_graphNormal ct reached stopped).certificate_iff ct

/-- The same observation decides the lexical owner on every endpoint. The
    two physical graphs and their paths do not need a node correspondence. -/
theorem Endpoint.binding_iff (e : Endpoint t g) (ct : t.Closed) (cert : Certificate t ask) :
    AddressLampingPaths.Binds ask v b ↔ ∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) v b edges := by
  obtain ⟨_, _, matching⟩ := e.matches ct
  have covers := (e.certificate_iff ct).mp cert
  exact (AddressLampingPaths.binds_iff matching covers).trans
    ((LampingProjection.accessBinds_iff _ _ matching).trans (LampingBindingCursor.binding_iff matching))

/-- Existence is required only for an actual whole-net halt accepted by the
    fixed reports. There is no need to normalize an arbitrary source term. -/
def HasEndpoints (D : Reports) : Prop :=
  ∀ h : Halt, accepted D h → ∃ g, Endpoint h.term g

theorem hasEndpoints_iff (D : Reports) : HasEndpoints D ↔ LampingPublicCriterion.normalHalts D := by
  constructor
  · intro ends h allowed
    obtain ⟨v, nf⟩ := (exists_iff h.closed).mp (ends h allowed)
    exact ⟨v, (LampingProjection.lampingResult_iff h.closed).mpr nf⟩
  · intro halts h allowed
    obtain ⟨v, result⟩ := halts h allowed
    exact (exists_iff h.closed).mpr ⟨v, (LampingProjection.lampingResult_iff h.closed).mp result⟩

def CoversEndpoints (D : Reports) (expose : TerminalGraph → V) (decode : V → Query) : Prop :=
  ∀ (h : Halt), accepted D h → ∀ g, Endpoint h.term g →
    Covered (decode (expose (retained h.last))) g (.inl ())

theorem certifies_iff (D : Reports) (expose : TerminalGraph → V) (decode : V → Query) :
    Certifies D expose decode ↔ HasEndpoints D ∧ CoversEndpoints D expose decode := by
  constructor
  · intro cert
    constructor
    · intro h allowed
      obtain ⟨g, schemas, trace, normal, _⟩ := cert h allowed
      exact ⟨g, ⟨schemas, trace⟩, normal⟩
    · intro h allowed g e
      exact (e.certificate_iff h.closed).mp (cert h allowed)
  · rintro ⟨ends, covers⟩ h allowed
    obtain ⟨g, e⟩ := ends h allowed
    exact (e.certificate_iff h.closed).mpr (covers h allowed g e)

/-- When two physical halts display the same retained graph information,
    compare only addresses observed on both AG graphs. The variable shape
    includes its de Bruijn index. -/
def AgreeOnAddresses (D : Reports) (expose : TerminalGraph → V) : Prop :=
  ∀ (h j : Halt), accepted D h → accepted D j →
    expose (retained h.last) = expose (retained j.last) →
    ∀ g k, Endpoint h.term g → Endpoint j.term k →
      ∀ p a b, Shape g (.inl ()) p a → Shape k (.inl ()) p b → a = b

/-- Graph-side criterion for a single decoder, including halts from
    different sources or different placements with the same visible value. -/
theorem decoder_iff (D : Reports) (expose : TerminalGraph → V) :
    (∃ decode, Certifies D expose decode) ↔ HasEndpoints D ∧ AgreeOnAddresses D expose := by
  constructor
  · rintro ⟨decode, cert⟩
    obtain ⟨ends, covers⟩ := (certifies_iff D expose decode).mp cert
    refine ⟨ends, ?_⟩
    intro h j ah aj same g k eg ek p a b left right
    have ha := covers h ah g eg p a left
    have hb := covers j aj k ek p b right
    rw [same] at ha
    exact Option.some.inj (ha.symm.trans hb)
  · rintro ⟨ends, agree⟩
    apply (RetainedAddressCriterion.terminal_iff D expose).mpr
    refine ⟨(hasEndpoints_iff D).mp ends, ?_⟩
    intro h j ah aj same v w hv hw
    obtain ⟨g, eg⟩ := ends h ah
    obtain ⟨k, ek⟩ := ends j aj
    have ml := (eg.matches_iff h.closed).mpr ((LampingProjection.lampingResult_iff h.closed).mp hv)
    have mr := (ek.matches_iff j.closed).mpr ((LampingProjection.lampingResult_iff j.closed).mp hw)
    apply (AddressLampingPaths.common_addresses _ _).mp
    intro p a b ha hb
    exact agree h j ah aj same g k eg ek p _ _
      ((AddressLampingPaths.shape_iff ml).mpr (by simp [ha]))
      ((AddressLampingPaths.shape_iff mr).mpr (by simp [hb]))

end S8S10.PortOrigin.LampingNormalEndpoint
