import S8S10.NativeTerminalSemanticCorrespondence
import S8S10.ClassicalReferenceSpecification

namespace S8S10.PortOrigin.NativeReadbackValidation

open Lamping AG
open AG.Readback (ExecutableNet)
open NativeFanRelabelling (FanControls)
open ClassicalReadbackTransport (Transfers)
open LampingProjection (encode)
open LampingReferenceFactor (GraphFor initial)

/-- The reference may be any finite upstream checkpoint. A successful
    native read supplies matching and lexical scope on the physical side.
    Normality is checked on the returned syntax. No source NF is supplied. -/
theorem normal_iff_paths {t v : Term} (closed : t.Closed)
    {physical : ExecutableNet Unit} (fans : FanControls physical.graph.net)
    (run : physical.runFuel () fuel = .done (encode v)) :
    t.NormalFormOf v ↔ v.normal = true ∧
      ∃ reference : GraphFor t, GraphReachable (initial t) reference ∧
        Transfers reference (.inl ()) physical.graph () := by
  letI := physical.nodeEquality
  letI := physical.wireEquality
  obtain ⟨inputs, _, matching⟩ := NativeTerminalSemanticCorrespondence.run_semantics fans run
  constructor
  · intro result
    obtain ⟨reference, endpoint⟩ := (LampingNormalEndpoint.exists_iff closed).mpr ⟨v, result⟩
    exact ⟨result.2, reference, endpoint.1,
      (ClassicalReadbackTransport.transfers_iff_matches ((endpoint.matches_iff closed).mpr result) inputs).mpr matching⟩
  · rintro ⟨normal, reference, ⟨_, trace⟩, covers⟩
    obtain ⟨_, _, u, _, _, _, _, reduces, refMatch, _⟩ := LampingProjection.project closed reference trace
    have nativeMatch := (ClassicalReadbackTransport.transfers_iff_matches refMatch inputs).mp covers
    have same := LampingProjection.encode_injective (nativeMatch.unique matching)
    exact ⟨same ▸ reduces, normal⟩

/-- For the same finite checkpoint, a single forward coverage of addresses
    also transports binding queries in both directions, including failures. -/
theorem binding_iff {t v : Term} (closed : t.Closed)
    {physical : ExecutableNet Unit} (fans : FanControls physical.graph.net)
    (run : physical.runFuel () fuel = .done (encode v))
    {reference : GraphFor t} (reached : GraphReachable (initial t) reference)
    (covers : Transfers reference (.inl ()) physical.graph ()) (use owner : Source.Addr) :
    LampingProjection.AccessBinds physical.graph.net () use owner ↔
      ∃ edges, LampingBindingCursor.LexicalLoop reference.net (.inl ()) use owner edges := by
  letI := physical.nodeEquality
  letI := physical.wireEquality
  obtain ⟨inputs, _, nativeMatch⟩ := NativeTerminalSemanticCorrespondence.run_semantics fans run
  obtain ⟨_, trace⟩ := reached
  obtain ⟨_, _, _, _, _, _, _, _, refMatch, _⟩ := LampingProjection.project closed reference trace
  have other := (ClassicalReadbackTransport.transfers_iff_matches refMatch inputs).mp covers
  have same := other.unique nativeMatch
  exact (LampingProjection.accessBinds_iff _ _ nativeMatch).trans
    (LampingBindingCursor.binding_iff (same ▸ refMatch))

open CompleteKeyReference (Reports)
open CompleteKeySpecification (Halt)
open LampingPublicCriterion (TerminalGraph retained)
open ClassicalReferenceSpecification (Translation TerminalTransfer)

/-- Exact remaining proof obligation for a terminal-only fan graph translation.
    The native reader proves its own domain. The classical checkpoint does
    not need to be a terminal graph and can be the first suitable prefix. -/
theorem terminal_iff (D : Reports) (translate : Translation TerminalGraph Unit)
    (controls : ∀ {view net root}, translate view = some (net, root) → FanControls net.graph.net) :
    TerminalTransfer D id translate ↔
      ∀ {A t fs r}, t.Closed → Halt D A t fs r →
        ∃ (net : ExecutableNet Unit) (v : Term) (k : Nat), translate (retained r) = some (net, ()) ∧
          net.runFuel () k = .done (encode v) ∧ v.normal = true ∧
          ∃ reference : GraphFor t, GraphReachable (initial t) reference ∧
            Transfers reference (.inl ()) net.graph () := by
  constructor
  · intro transfer A t fs r closed halt
    obtain ⟨net, ⟨⟩, converted, inputs, clear, reference, endpoint, covers⟩ := transfer closed halt
    obtain ⟨_, v, nf, _, k, run⟩ :=
      (ClassicalReadbackTransport.terminal_readback_iff closed endpoint net () inputs clear).mp covers
    exact ⟨net, v, k, converted, run, nf.2, reference, endpoint.1, covers⟩
  · intro validation A t fs r closed halt
    obtain ⟨net, v, k, converted, run, normal, reference, reached, covers⟩ := validation closed halt
    letI := net.nodeEquality
    letI := net.wireEquality
    obtain ⟨inputs, clear, matching⟩ := NativeTerminalSemanticCorrespondence.run_semantics (controls converted) run
    obtain ⟨_, trace⟩ := reached
    obtain ⟨_, _, _, _, _, _, _, _, refMatch, _⟩ := LampingProjection.project closed reference trace
    have other := (ClassicalReadbackTransport.transfers_iff_matches refMatch inputs).mp covers
    have same := other.unique matching
    have referenceReads : Matches reference.net (.inl ()) (encode v) := same ▸ refMatch
    have rootNormal := (AddressLampingPaths.normal_iff referenceReads).mpr
      ((LampingProjection.betaNF_encode v).mpr normal)
    exact ⟨net, (), converted, inputs, clear, reference, ⟨⟨_, trace⟩, rootNormal⟩, covers⟩

end S8S10.PortOrigin.NativeReadbackValidation
