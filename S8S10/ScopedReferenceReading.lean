import S8S10.NativeReadbackValidation
import S8S10.NativeTerminalScopeBound

namespace S8S10.PortOrigin.ScopedReferenceReading

open Lamping AG
open AG.Readback (ExecutableNet)
open LampingPublicCriterion (TerminalGraph retained)
open LampingProjection (encode)
open CompleteKeySpecification (Contract Halt)
open CompleteKeyReference (Reports reader)
open ReachableSourceReference (closedInputs ExpansionClosed)
open NativeTerminalSemanticCorrespondence (withScopes)

/-- This observer sees the retained graph only. The graph bounds every
    scope assignment to search. Only the execution fuel is quantified. -/
def reading : VisibleTerminalReference.Reading TerminalGraph where
  denotes view v := ∃ k, NativeTerminalScopeBound.read view k = some (encode v)
  unique := by
    intro view v w first second
    obtain ⟨_,_,left⟩ := (NativeTerminalScopeBound.read_iff view).mp first
    obtain ⟨_,_,right⟩ := (NativeTerminalScopeBound.read_iff view).mp second
    exact LampingProjection.encode_injective (NativeTerminalScopeSearch.retained_unique left right)

/-- Compare the same retained wires, with reconstructed lambda scopes, to
    one accessible classical checkpoint. Neither side supplies a source NF. -/
def projects (t : Term) (view : TerminalGraph) : Prop :=
  ∃ base : ExecutableNet Unit, LampingReadbackConstruction.translate view = some base ∧
    letI := base.nodeEquality
    letI := base.wireEquality
    ∃ width : base.graph.Node → Nat,
      let physical := ExecutableNet.ofNet (withScopes base.graph.net width)
      ∃ (v : Term) (k : Nat), physical.runFuel () k = .done (encode v) ∧ v.normal = true ∧
        ∃ reference : LampingReferenceFactor.GraphFor t,
          GraphReachable (LampingReferenceFactor.initial t) reference ∧
          ClassicalReadbackTransport.Transfers reference (.inl ()) physical.graph ()

theorem projects_iff (closed : t.Closed) :
    projects t view ↔ ∃ v, reading.denotes view v ∧ t.NormalFormOf v := by
  constructor
  · rintro ⟨base, fromView, width, v, k, run, normal, reference, reached, paths⟩
    letI := base.nodeEquality
    letI := base.wireEquality
    let physical := ExecutableNet.ofNet (withScopes base.graph.net width)
    have fans : NativeFanRelabelling.FanControls physical.graph.net :=
      NativeTerminalSemanticCorrespondence.translated_controls (net := base) fromView
    have ⟨inputs, clear, matching⟩ := NativeTerminalSemanticCorrespondence.run_semantics
      (g := withScopes base.graph.net width) fans run
    exact ⟨v, (NativeTerminalScopeBound.read_iff view).mpr ((NativeTerminalScopeSearch.retained_result_iff view).mpr
      ⟨base, fromView, width, inputs, clear, matching⟩),
      (NativeReadbackValidation.normal_iff_paths (physical := physical) closed fans run).mpr
        ⟨normal, reference, reached, paths⟩⟩
  · rintro ⟨v, seen, nf⟩
    obtain ⟨base, fromView, width, inputs, clear, matchV⟩ :=
      (NativeTerminalScopeSearch.retained_result_iff view).mp ((NativeTerminalScopeBound.read_iff view).mp seen)
    letI := base.nodeEquality
    letI := base.wireEquality
    obtain ⟨k, run⟩ := AG.Readback.readbackFuel_terminates matchV inputs clear
    let physical := ExecutableNet.ofNet (withScopes base.graph.net width)
    have fans : NativeFanRelabelling.FanControls physical.graph.net :=
      NativeTerminalSemanticCorrespondence.translated_controls (net := base) fromView
    exact ⟨base, fromView, width, v, k, run,
      (NativeReadbackValidation.normal_iff_paths (physical := physical) closed fans run).mp nf⟩

/-- Specialize the existing BK reference contract to the graph-only observer.
    These obligations are on precisely the originally quantified inputs,
    histories and whole-net halts. -/
theorem contract_iff (D : Reports) :
    Contract D (reading.observe retained) ↔
      LampingReportAgreement.StableBindings (reader D) closedInputs ∧
      (∀ {A t fs r}, t.Closed → Halt D A t fs r → projects t (retained r)) ∧
      ExpansionClosed (reader D) := by
  rw [LampingReportAgreement.contract_iff]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · intro ends A t fs r closed halt
    obtain ⟨has, v, seen, result⟩ := ends closed halt
    exact (projects_iff closed).mpr ⟨v, seen, (LampingProjection.lampingResult_iff closed).mp
      ((NeededResultSpec.graph_result_iff closed).mpr ⟨has,result⟩)⟩
  · intro checks A t fs r closed halt
    obtain ⟨v, seen, nf⟩ := (projects_iff closed).mp (checks closed halt)
    obtain ⟨has, result⟩ := (NeededResultSpec.graph_result_iff closed).mp
      ((LampingProjection.lampingResult_iff closed).mpr nf)
    exact ⟨has, v, seen, result⟩

/-- Once the three native obligations hold, testing the original BK question
    can use this executable reference readback at exactly the candidate's
    stated cost bound. The proof constructs only the reference representative. -/
theorem bookkeeping (D : Reports) (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound)
    (sites : LampingReportAgreement.StableBindings (reader D) closedInputs)
    (terminals : ∀ {A t fs r}, t.Closed → Halt D A t fs r → projects t (retained r))
    (standard : ExpansionClosed (reader D)) :
    ∃ o, ReachableSourceReference.Represents (reader D) closedInputs o ∧
      (ClassicalReferenceSpecification.HasBookkeeping D id I physical F ↔
        ∃ B : Implementation L M, MeetsSpec (SourceTableReference.paired (reader D)) o
          B I physical F (reading.observe retained)) := by
  have contract := (contract_iff D).mpr ⟨sites,terminals,standard⟩
  obtain ⟨o,rep,adequate⟩ := (CompleteKeySpecification.specification ..).mpr contract
  exact ⟨o, rep, ClassicalReferenceSpecification.problem_at_reference D id I physical F rep reading adequate⟩

end S8S10.PortOrigin.ScopedReferenceReading
