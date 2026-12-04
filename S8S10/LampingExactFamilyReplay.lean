import S8S10.LampingSitePortOrders
import S8S10.LampingPortContinuation
import S8S10.RepresentativePortReplay
import Lamping.Lamping.FiniteGivenFamilyReplay

namespace S8S10.PortOrigin.LampingExactFamilyReplay

open Lamping
open Lambda (Path ParallelStep ParallelHistory PermEq CompleteDerivation CompleteFamilyStep)
open Lambda.Labelled (LTerm INIT)
open AG (Boundary ActualNet LabelledGraphEvent LabelledGraphProjection)
open AG.Readback (ExecutableNet)
open AG.ExposureScheduling
open LampingProjection (address encode)
open LampingPortContinuation (Point start script)
open RepresentativePortReplay (FamilyScript)

/-- Chronological ordinary contraction paths, grouped by the parallel
    steps of the source history. An empty parallel step gives an empty block. -/
def blocks : {src dst : Lambda.Term} → ParallelHistory src dst → List (List Path)
  | _, _, .nil _ => []
  | _, _, .cons first rest => first.paths :: blocks rest

theorem blocks_append (x : ParallelHistory src mid) (y : ParallelHistory mid dst) :
    blocks (x.append y) = blocks x ++ blocks y := by
  induction x with
  | nil => rfl
  | cons h _ ih => exact congrArg (h.paths :: ·) (ih y)

theorem blocks_flatten (x : ParallelHistory src dst) : (blocks x).flatten = x.derivation.paths := by
  induction x with
  | nil => rfl
  | cons h _ ih => exact congrArg (h.paths ++ ·) ih

section Upstream
variable {original current : LTerm} [DecidableEq (Boundary original.erase)]
variable {directions : Boundary original.erase → Bool}

/-- Choose the prescribed order at the beta site exposed by the actual
    graph program. The previously committed projection stays unchanged.
    The new event records both the physical fiber and the requested paths. -/
theorem stage (graph : ExecutableNet (Boundary original.erase))
    (initial : INIT original) (closed : Lambda.Closed original.erase)
    {raw prior : ParallelHistory original.erase current.erase}
    (actual : LabelledGraphProjection (ActualNet.initial original.erase) graph.graph
      (.inl ()) schemas original current raw)
    (domain : AuxExposureDomain graph.graph (.inl ()) current.erase directions)
    (perm : PermEq raw prior) (same : raw.derivation.paths = prior.derivation.paths)
    (given : ParallelStep F current.erase next) (family : CompleteFamilyStep prior given) :
    let exposed := computeGivenFamilyExposure graph domain family
      (fun r => labelledExposureOccurrence_of_redex current (actual.label_history.closed closed) r)
    ∃ (target : LTerm) (step : ParallelStep (exposed.betaRecipe.site.betaSyntaxFiber (.inl ()) current.erase)
      current.erase target.erase) (endpoint : target.erase = next),
      LabelledGraphEvent (.beta exposed.access.connection.appIndex) exposed.target.graph
        exposed.betaRecipe.target.graph (.inl ()) current target (.single step) ∧
      step.paths = given.paths ∧
      LabelledGraphProjection (ActualNet.initial original.erase) exposed.betaRecipe.target.graph
        (.inl ()) ((schemas ++ exposed.schemas) ++ [.beta exposed.access.connection.appIndex])
        original target (raw.append (.single step)) ∧
      PermEq (endpoint ▸ raw.append (.single step)) (prior.append (.single given)) ∧
      AuxExposureDomain exposed.betaRecipe.target.graph (.inl ()) next directions := by
  let exposed := computeGivenFamilyExposure graph domain family
    (fun r => labelledExposureOccurrence_of_redex current (actual.label_history.closed closed) r)
  have arrived := actual.append_auxiliary exposed.trace exposed.auxOnly
  have member := (selectGivenFamilyRepresentative family).property
  have eqD := Lambda.Derivation.ext same
  obtain ⟨target,old,_,oldLabels,endpoint,matching⟩ :=
    exposedBetaReplay_givenStage exposed initial closed arrived prior eqD given family member
  subst next
  have members := exposedBetaFiber_iff_givenSelection exposed initial closed arrived prior eqD given family member
  let step := given.reindex _ (fun p => (members p).symm)
  obtain ⟨target',labels,_⟩ := Lambda.Labelled.lift_history step.derivation.valid current rfl
  have eqLabel : target' = target :=
    Lambda.Labelled.ParallelStep.labelled_unique step old rfl labels oldLabels
  let recipe := exposed.betaRecipe
  have ev : LabelledGraphEvent (.beta exposed.access.connection.appIndex) exposed.target.graph
      recipe.target.graph (.inl ()) current target (.single step) :=
    .beta recipe.kept recipe.site recipe.sourceIso (.refl _) step.complete (eqLabel ▸ labels) step.target_eq
  obtain ⟨flow⟩ := exposed.domain.flow
  obtain ⟨depths,zero,⟨balanced⟩⟩ := exposed.domain.balanced
  have beta := recipe.actual_step
  exact ⟨target,step,rfl,ev,rfl,arrived.snoc_event ev,.comp perm (.selection step given members),
    beta.rootInputs flow exposed.domain.positive balanced zero exposed.domain.inputs
      exposed.domain.transparent exposed.domain.matching,
    matching,beta.transparency_indexed flow exposed.domain.positive balanced zero exposed.domain.transparent,
    beta.flowBalance flow,exposed.domain.positive,depths,zero,beta.indexed_balance balanced⟩

/-- Replay all rounds with literal equality of the chronological beta
    addresses. Auxiliary graph steps contribute no source addresses. -/
theorem finite_blocks (graph : ExecutableNet (Boundary original.erase)) (atInit : graph.graph = ActualNet.initial original.erase)
    (initial : INIT original) (closed : Lambda.Closed original.erase)
    (domain : AuxExposureDomain graph.graph (.inl ()) original.erase directions)
    {requested : ParallelHistory original.erase last} (complete : CompleteDerivation requested) :
    ∃ (result : ExecutableNet (Boundary original.erase)) (label : LTerm) (ss : List AG.Schema)
      (raw : ParallelHistory original.erase label.erase) (endpoint : label.erase = last),
      LabelledGraphProjection (ActualNet.initial original.erase) result.graph (.inl ()) ss original label raw ∧
      PermEq (endpoint ▸ raw) requested ∧ raw.derivation.paths = requested.derivation.paths ∧ blocks raw = blocks requested ∧
      AuxExposureDomain result.graph (.inl ()) last directions := by
  induction complete with
  | nil =>
    refine ⟨graph,original,[],.nil _,rfl,?_,.refl _,rfl,rfl,domain⟩
    rw [atInit]
    exact .iso (.refl _)
  | step _ family ih =>
    obtain ⟨result,cur,ss,raw,endpoint,proj,perm,paths,sections,ok⟩ := ih
    cases endpoint
    obtain ⟨target,step,end_,_,chosen,projected,equiv,ok'⟩ :=
      stage result initial closed proj ok perm paths _ family
    refine ⟨_,target,_,_,end_,projected,equiv,?_,?_,ok'⟩
    · simp only [ParallelHistory.derivation_append,ParallelHistory.single_derivation,Lambda.Derivation.append,
        ParallelStep.derivation,paths,chosen]
    · simp only [blocks_append,ParallelHistory.single,blocks,sections,chosen]

theorem finite (graph : ExecutableNet (Boundary original.erase)) (atInit : graph.graph = ActualNet.initial original.erase)
    (initial : INIT original) (closed : Lambda.Closed original.erase)
    (domain : AuxExposureDomain graph.graph (.inl ()) original.erase directions)
    {requested : ParallelHistory original.erase last} (complete : CompleteDerivation requested) :
    ∃ (result : ExecutableNet (Boundary original.erase)) (label : LTerm) (ss : List AG.Schema)
      (raw : ParallelHistory original.erase label.erase) (endpoint : label.erase = last),
      LabelledGraphProjection (ActualNet.initial original.erase) result.graph (.inl ()) ss original label raw ∧
      PermEq (endpoint ▸ raw) requested ∧ raw.derivation.paths = requested.derivation.paths ∧
      AuxExposureDomain result.graph (.inl ()) last directions := by
  obtain ⟨g,a,ss,x,e,p,perm,same,_,dom⟩ := finite_blocks graph atInit initial closed domain complete
  exact ⟨g,a,ss,x,e,p,perm,same,dom⟩

end Upstream

theorem from_label_blocks {src last : Lambda.Term} (original : LTerm) (sourceEq : original.erase = src)
    (initial : INIT original) (closed : Lambda.Closed src)
    (requested : ParallelHistory src last) (complete : CompleteDerivation requested) :
    ∃ (g : ExecutableNet (Boundary original.erase)) (a : LTerm) (ss : List AG.Schema) (x : ParallelHistory original.erase a.erase),
      LabelledGraphProjection (ActualNet.initial original.erase) g.graph (.inl ()) ss original a x ∧
      x.derivation.paths = requested.derivation.paths ∧ blocks x = blocks requested := by
  subst src
  obtain ⟨g,a,ss,x,_,proj,_,same,sections,_⟩ :=
    finite_blocks (ExecutableNet.initial _) rfl initial closed (LampingProjection.initial_domain closed) complete
  exact ⟨g,a,ss,x,proj,same,sections⟩

theorem point_blocks (ct : t.Closed) (requested : ParallelHistory (encode t) last)
    (complete : CompleteDerivation requested)
    (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) (script requested) = some s) :
    ∃ g ss a x, Point t g ss a x s ∧ x.derivation.paths = requested.derivation.paths ∧ blocks x = blocks requested := by
  obtain ⟨g,a,ss,x,proj,same,sections⟩ := from_label_blocks (LampingPortContinuation.start t)
    (Lambda.Labelled.erase_initLabels _) (Lambda.Labelled.init_is_INIT _) ((LampingProjection.index_scoped t 0).mpr ct) requested complete
  have exactScript : script x = script requested := congrArg (List.map address) same
  obtain ⟨u,go,erased⟩ := LampingProjection.replay_history (s := FiniteSourceHistory.initial t) x.derivation.valid
    (by simp only [FiniteSourceHistory.initial_erase,LampingPortContinuation.start,Lambda.Labelled.erase_initLabels])
  have sameState := Option.some.inj (go.symm.trans (exactScript.symm ▸ ran))
  exact ⟨g.graph,ss,a,x,⟨proj,exactScript.symm ▸ ran,sameState ▸ erased⟩,same,sections⟩

/-- A family script reaching this particular marked checkpoint has an
    actual graph projection with the very same script and marked endpoint. -/
theorem point (ct : t.Closed) (family : FamilyScript t xs) (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s) :
    ∃ g ss a x, Point t g ss a x s ∧ script x = xs := by
  obtain ⟨v,requested,legal,addresses⟩ := family
  obtain ⟨g,ss,a,x,p,same,_⟩ := point_blocks ct requested legal (addresses.symm ▸ ran)
  exact ⟨g,ss,a,x,p,(congrArg (List.map address) same).trans addresses⟩

theorem point_exists (ct : t.Closed) (family : FamilyScript t xs) :
    ∃ g ss a x s, Point t g ss a x s ∧ script x = xs := by
  obtain ⟨v,req,complete,paths⟩ := family
  obtain ⟨s,ran,_⟩ := LampingProjection.replay_history (s := FiniteSourceHistory.initial t)
    req.derivation.valid (congrArg encode (FiniteSourceHistory.initial_erase _))
  obtain ⟨g,ss,a,x,p,same⟩ := point ct ⟨v,req,complete,paths⟩ (paths ▸ ran)
  exact ⟨g,ss,a,x,s,p,same⟩

/-- One more requested family extends the caller's particular point. The
    returned tail projection starts on its graph, the marked replay starts
    in its saved tree, and the next domain permits a further such extension. -/
theorem point_stage (ct : t.Closed) {graph : ExecutableNet (Boundary (LampingPortContinuation.start t).erase)}
    (p : Point t graph.graph ss a raw s)
    (domain : AuxExposureDomain graph.graph (.inl ()) a.erase directions)
    {prior : ParallelHistory (LampingPortContinuation.start t).erase a.erase}
    (perm : PermEq raw prior) (same : raw.derivation.paths = prior.derivation.paths)
    (given : ParallelStep F a.erase next) (family : CompleteFamilyStep prior given) :
    ∃ (result : ExecutableNet (Boundary (LampingPortContinuation.start t).erase))
      (ds : List AG.Schema) (b : LTerm) (tail : ParallelHistory a.erase b.erase)
      (u : Development.Marked) (endpoint : b.erase = next),
      LabelledGraphProjection graph.graph result.graph (.inl ()) ds a b tail ∧
      tail.derivation.paths = given.paths ∧
      FiniteSourceHistory.run s (given.paths.map address) = some u ∧
      Point t result.graph (ss ++ ds) b (raw.append tail) u ∧
      PermEq (endpoint ▸ raw.append tail) (prior.append (.single given)) ∧
      AuxExposureDomain result.graph (.inl ()) next directions := by
  have closed : Lambda.Closed (LampingPortContinuation.start t).erase := by
    simpa only [LampingPortContinuation.start,Lambda.Labelled.erase_initLabels] using
      (LampingProjection.index_scoped t 0).mpr ct
  let exposed := computeGivenFamilyExposure graph domain family
    (fun r => labelledExposureOccurrence_of_redex a (p.projected.label_history.closed closed) r)
  obtain ⟨b,step,endpoint,ev,paths,_,equiv,dom⟩ :=
    stage graph (Lambda.Labelled.init_is_INIT _) closed p.projected domain perm same given family
  have leg := (exposed.trace.labelled_auxiliary_projection exposed.auxOnly (.inl ()) a).snoc_event ev
  let tail := ParallelHistory.single step
  have exactPaths : tail.derivation.paths = given.paths := by
    simpa only [tail,ParallelHistory.single_derivation] using paths
  obtain ⟨u,ran,atEnd⟩ := LampingProjection.replay_history tail.derivation.valid p.erased
  refine ⟨exposed.betaRecipe.target,_,b,tail,u,endpoint,leg,exactPaths,exactPaths ▸ ran,
    ⟨LampingPortContinuation.append p.projected leg,?_,atEnd⟩,equiv,dom⟩
  rw [LampingPortContinuation.script_append,FiniteSourceHistory.run_append,p.marked]
  exact ran

end S8S10.PortOrigin.LampingExactFamilyReplay
