import S8S10.LampingSocketAccess
import Lamping.Lamping.FiniteGivenFamilyReplay
import Lamping.Lamping.LabelledProjectionSemantics
import Lamping.Lambda.InitialFamilies
import Lamping.Lambda.SingleContraction

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open Lamping.AG (ActualNet Boundary GraphTrace Matches)
open Lambda.Labelled (LTerm initLabels)
open AG.ExposureScheduling (AuxExposureDomain FiniteAuxExposure finiteAuxExposure)

theorem initial_domain (closed : Lambda.Closed src) :
    AuxExposureDomain (ActualNet.initial src) (.inl ()) src AG.initialBoundaryPolarity :=
  ⟨(AG.encode_closed_independence src closed 0).rootInputs,AG.encode_closed_matches _ closed 0,
    AG.encode_closed_transparency _ closed 0,AG.encode_flowBalance _ 0,rfl,
    AG.boundaryDepthAt 0,rfl,AG.encode_indexed_balance _ 0⟩

/-- Initialize Flatency's replay theorem using its compiler invariants.
    The matching graph is reached from the original input encoding. -/
theorem realize_family {src dst : Lambda.Term} (closed : Lambda.Closed src)
    (requested : Lambda.ParallelHistory src dst) (complete : Lambda.CompleteDerivation requested) :
    ∃ (target : ActualNet (Boundary src)) (schemas : List AG.Schema),
      GraphTrace (ActualNet.initial src) target schemas ∧ Matches target.net (.inl ()) dst := by
  suffices labelled : ∀ (original : LTerm), original.erase = src → Lambda.Labelled.INIT original →
      ∃ (target : ActualNet (Boundary src)) (schemas : List AG.Schema),
        GraphTrace (ActualNet.initial src) target schemas ∧ Matches target.net (.inl ()) dst from
    labelled (initLabels src) (Lambda.Labelled.erase_initLabels _) (Lambda.Labelled.init_is_INIT _)
  intro original same init
  subst src
  classical
  let graph := AG.Readback.ExecutableNet.initial original.erase
  obtain ⟨last,_,schemas,_,_,projection,_,result⟩ :=
    AG.ExposureScheduling.finiteGivenFamilyReplay graph rfl init closed (initial_domain closed) complete
  exact ⟨last.graph,schemas,projection.graph_trace,result.matching⟩

theorem initial_family (turn : Lambda.BetaAt t p u) :
    Lambda.CompleteFamilyStep (.nil t) (Lambda.singleContraction turn) := by
  constructor
  · intro q mem
    cases List.mem_singleton.mp mem
    exact turn.redex
  · refine ⟨⟨p,turn.redex⟩,List.mem_singleton_self _,?_⟩
    intro s
    rw [Lambda.initial_families_injective]
    exact ⟨fun h => Subtype.ext (List.mem_singleton.mp h).symm,
      fun h => by cases h; exact List.mem_singleton_self _⟩

/-- The actual beta site represents exactly the prescribed occurrence.
    The exposure supplies an auxiliary-only trace and the final beta recipe. -/
def FirstExposure (src : Lambda.Term) (p : Lambda.Path) (target : ActualNet (Boundary src))
    (schemas : List AG.Schema) : Prop :=
  ∃ (redex : Lambda.RedexOcc src) (exposed : FiniteAuxExposure (AG.Readback.ExecutableNet.initial src)
      (.inl ()) src redex AG.initialBoundaryPolarity),
    redex.val = p ∧ target = exposed.betaRecipe.target.graph ∧
    schemas = exposed.schemas ++ [.beta exposed.access.connection.appIndex] ∧
    ∀ q, q ∈ exposed.betaRecipe.site.betaSyntaxFiber (.inl ()) src ↔ q = p

private theorem expose_first {original : LTerm} (init : Lambda.Labelled.INIT original)
    (closed : Lambda.Closed src) (same : original.erase = src) (turn : Lambda.BetaAt src p dst) :
    ∃ (target : ActualNet (Boundary src)) (schemas : List AG.Schema), FirstExposure src p target schemas ∧
      GraphTrace (ActualNet.initial src) target schemas ∧ Matches target.net (.inl ()) dst := by
  subst src
  let graph := AG.Readback.ExecutableNet.initial original.erase
  let redex : Lambda.RedexOcc original.erase := ⟨p,turn.redex⟩
  let exposed := finiteAuxExposure redex
    (AG.ExposureScheduling.labelledExposureOccurrence_of_redex original closed redex)
    graph (initial_domain closed)
  have projected := exposed.trace.labelled_auxiliary_projection exposed.auxOnly (.inl ()) original
  let given := Lambda.singleContraction turn
  have family := initial_family turn
  have member : redex.val ∈ [p] := List.mem_singleton_self _
  have fiber := AG.ExposureScheduling.exposedBetaFiber_iff_givenSelection exposed init closed
    projected (.nil _) rfl given family member
  obtain ⟨_,_,event,_,_,matchesDst⟩ := AG.ExposureScheduling.exposedBetaReplay_givenStage
    exposed init closed projected (.nil _) rfl given family member
  exact ⟨_,_,⟨redex,exposed,rfl,rfl,rfl,fun q => (fiber q).trans List.mem_singleton⟩,
    (projected.snoc_event event).graph_trace,matchesDst⟩

/-- Any chosen *first* source beta has an actual Lamping endpoint. The
    initial occurrences belong to distinct families, so no completeness
    premise is required of the caller. -/
theorem realize_first (closed : t.Closed)
    (turn : FiniteSourceHistory.step (FiniteSourceHistory.initial t) p = some u) :
    ∃ (target : ActualNet (Boundary (encode t))) (schemas : List AG.Schema),
      FirstExposure (encode t) (p.map direction) target schemas ∧
      GraphTrace (ActualNet.initial (encode t)) target schemas ∧
      Matches target.net (.inl ()) (encode u.erase) := by
  have beta := beta_at turn
  rw [FiniteSourceHistory.initial_erase] at beta
  exact expose_first (Lambda.Labelled.init_is_INIT _) ((index_scoped t 0).mpr closed)
    (Lambda.Labelled.erase_initLabels _) beta

/-- For a proposed initial source cut, one reachable graph tests all the
    native socket observations. The comparison leaves the choice of cut for
    a particular encounter and the coverage of its sockets to the caller. -/
theorem first_socket_spec (closed : t.Closed)
    (turn : FiniteSourceHistory.step (FiniteSourceHistory.initial t) cut = some next) :
    ∃ (target : ActualNet (Boundary (encode t))) (schemas : List AG.Schema),
      GraphTrace (ActualNet.initial (encode t)) target schemas ∧
      ∀ (r : RefState) (p n : Nat) (choice : Bool),
        BindingChoice.select (PropagatedSocket.table r (FiniteSourceHistory.initial t) next p n) =
            some choice ↔
          LampingSocketAccess.Ready r p n ∧ ∀ d, PreservesBinding (fun i j => ∃ v b,
            LampingSocketAccess.Cell target.net (.inl ()) r p n (FiniteSourceHistory.initial t)
              next i j v b) d ↔ d = choice := by
  obtain ⟨target,schemas,_,trace,matching⟩ := realize_first closed turn
  exact ⟨target,schemas,trace,fun _ _ _ _ => LampingSocketAccess.select_iff _ _ matching⟩

end S8S10.PortOrigin.LampingProjection
