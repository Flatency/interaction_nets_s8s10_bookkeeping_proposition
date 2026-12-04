import S8S10.LampingFanDispatch
import S8S10.CompleteKeyLampingStandard

namespace S8S10.PortOrigin.LampingReportAgreement

open Lamping AG
open Lamping.Graph (FiniteNames)
open LampingContextCoverage (Domain Visible Covers)
open Lamping.AG.ExposureScheduling (computeControlPairSchema)
open SourceTableSemantics (Reader Justifies)
open SourceDecisionView (Site Inputs)
open CompleteKeySpecification (Contract)
open CompleteKeyReference (Reports reader)

/-- The source observation may use different exterior path segments and
    contexts for different occurrences, even within the same cell. -/
abbrev Paths {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W] (g : Graph.Net signature N B W) :=
  Bool → Bool → List (AG.Endpoint g) → List (AG.Endpoint g) → Context → Context → Prop

section Graph
variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Graph.Net signature N B W}

def outside (p : LampingRootFanSite.Site g) (test : Paths g) : Domain := fun x y u v =>
  ∃ pre post a b, test x y pre post a b ∧ LampingAmbientFan.outside p pre post a b x y u v

def passes (p : LampingRootFanSite.Site g) (test : Paths g) (x y : Bool) : Prop :=
  ∃ pre post a b, test x y pre post a b ∧ Labelling g (pre ++ p.segments x y ++ post) a b

theorem visible (p : LampingRootFanSite.Site g) (test : Paths g) :
    Visible (outside p test) (g.label p.left.val).index (g.label p.right.val).index x y ↔ passes p test x y := by
  constructor
  · rintro ⟨u,v,⟨pre,post,a,b,obs,sides⟩,route⟩
    exact ⟨pre,post,a,b,obs,LampingAmbientFan.plug p sides route⟩
  · rintro ⟨pre,post,a,b,obs,path⟩
    obtain ⟨u,v,sides,route⟩ := (LampingAmbientFan.visible_iff p).mpr path
    exact ⟨u,v,⟨pre,post,a,b,obs,sides⟩,route⟩

abbrev dispatch (p : LampingRootFanSite.Site g) :=
  (computeControlPairSchema .fan .fan (g.label p.left.val).index (g.label p.right.val).index).bind LampingFanDispatch.decision

/-- Obtain the oriented upstream schema from a labelled traversal in this
    graph. The orientation is retained before projecting to ANN or COMM. -/
theorem schema_of_pass (p : LampingRootFanSite.Site g) (seen : passes p test x y) :
    ∃ sc, computeControlPairSchema .fan .fan (g.label p.left.val).index (g.label p.right.val).index = some sc ∧
      ExposureScheduling.OrientedControlSchemaFits sc .fan .fan (g.label p.left.val).index (g.label p.right.val).index := by
  obtain ⟨pre,post,_,_,_,path⟩ := seen
  obtain ⟨_,_,_,⟨route⟩,_⟩ := p.split x y pre post path
  have shape := route.left_control_shape .fan .fan (Or.inl rfl) _ _ x y
  obtain ⟨_,left,right⟩ := (leftRoute_labeling_iff ..).mp (shape ▸ route.labeling)
  exact ExposureScheduling.computeControlPairSchema_correct (Or.inl rfl) (Or.inl rfl) left right

theorem one_table (p : LampingRootFanSite.Site g) (test : Paths g) {w : FanJointWitness.Cells}
    (total : ∀ i j, (w i j).isSome = true)
    (aligned : ∀ i j, BindingChoice.binding w i j ↔ passes p test i j)
    (covers : ∀ i j, Covers (outside p test) (g.label p.left.val).index (g.label p.right.val).index i j) :
    BindingChoice.select w = dispatch p :=
  LampingFanDispatch.from_bindings _ _ total (fun i j => (aligned i j).trans (visible p test).symm) covers

end Graph

variable {R : Reader} {P : Inputs}

private theorem cross {w : FanJointWitness.Cells} (chosen : BindingChoice.select w = some b) :
    BindingChoice.binding w false true ↔ b = false := by
  have h := (((BindingChoice.select_eq_some_iff w b).mp chosen).2 b).mpr rfl false true
  cases b <;> simpa [Patch.supports_ann,Patch.supports_comm] using h.symm

/-- Readiness expressed entirely as observations on the four cells. -/
def Ready (w : FanJointWitness.Cells) : Prop :=
  (∀ i j, (w i j).isSome = true) ∧ BindingChoice.binding w false false ∧ BindingChoice.binding w true true ∧
    (BindingChoice.binding w false true ↔ BindingChoice.binding w true false)

theorem ready_iff (w : FanJointWitness.Cells) : Ready w ↔ (BindingChoice.select w).isSome = true := by
  constructor
  · rintro ⟨total,left,right,across⟩
    apply Option.isSome_iff_exists.mpr
    by_cases off : BindingChoice.binding w false true
    · refine ⟨false,BindingChoice.select_by_occupancy false total ?_⟩
      have other := across.mp off
      intro i j
      cases i <;> cases j <;> simp_all [Patch.supports_comm]
    · refine ⟨true,BindingChoice.select_by_occupancy true total ?_⟩
      have other := mt across.mpr off
      intro i j
      cases i <;> cases j <;> simp_all [Patch.supports_ann]
  · intro found
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨total,ok⟩ := (BindingChoice.select_eq_some_iff ..).mp hit
    have fits := (ok d).mpr rfl
    refine ⟨total,(fits false false).mp ?_,(fits true true).mp ?_,
      (fits false true).symm.trans (Iff.trans ?_ (fits true false))⟩ <;>
      cases d <;> simp [Patch.supports_ann,Patch.supports_comm]

/-- For an already aligned witness, one off-diagonal suffices to test all
    other decisive histories. They may carry different copy marks, and
    partially exposed reports can remain undecided. -/
theorem all_histories (s : Site R P) {anchor : FanJointWitness.Cells}
    (read : R s.term s.state s.positive s.negative xs anchor) (pick : BindingChoice.select anchor = some d) :
    (∀ b, s.allows b ↔ d = b) ↔
      ∀ ys w, R s.term s.state s.positive s.negative ys w → (BindingChoice.select w).isSome = true →
        (BindingChoice.binding w false true ↔ BindingChoice.binding anchor false true) := by
  constructor
  · intro all_ ys w got usable
    obtain ⟨b,ch⟩ := Option.isSome_iff_exists.mp usable
    have same := (all_ b).mp ⟨ys,w,got,ch⟩
    exact (cross ch).trans (same ▸ (cross pick).symm)
  · intro same b
    constructor
    · rintro ⟨ys,w,got,ch⟩
      have bits := (cross pick).symm.trans ((same ys w got (Option.isSome_iff_exists.mpr ⟨_,ch⟩)).symm.trans (cross ch))
      cases d <;> cases b <;> simp_all
    · rintro rfl
      exact ⟨xs,anchor,read,pick⟩

/-- A candidate-independent formulation of the entire pairing obligation.
    It quantifies over every reached native fan, including on divergent
    inputs, and makes no numerical or physical identification of graph fans. -/
def StableBindings (R : Reader) (P : Inputs) : Prop := ∀ s : Site R P, ∃ xs w,
  R s.term s.state s.positive s.negative xs w ∧ Ready w ∧
    ∀ ys z, R s.term s.state s.positive s.negative ys z → Ready z →
      (BindingChoice.binding z false true ↔ BindingChoice.binding w false true)

theorem determined_iff : ReachableSourceReference.Determined R P ↔ StableBindings R P := by
  constructor
  · intro resolved s
    obtain ⟨d,unique⟩ := resolved s
    obtain ⟨xs,w,read,pick⟩ := (unique d).mpr rfl
    exact ⟨xs,w,read,(ready_iff w).mpr (Option.isSome_iff_exists.mpr ⟨_,pick⟩),
      fun ys z got seen => (all_histories s read pick).mp unique ys z got ((ready_iff z).mp seen)⟩
  · intro stable s
    obtain ⟨xs,w,read,ready,agree⟩ := stable s
    obtain ⟨d,pick⟩ := Option.isSome_iff_exists.mp ((ready_iff w).mp ready)
    exact ⟨d,(all_histories s read pick).mpr (fun ys z got seen => agree ys z got ((ready_iff z).mpr seen))⟩

theorem contract_iff (D : Reports) (obs : ReferenceObservation) :
    Contract D obs ↔ StableBindings (reader D) ReachableSourceReference.closedInputs ∧
      CompleteKeyLampingStandard.EndsAtNeeded D obs ∧ ReachableSourceReference.ExpansionClosed (reader D) := by
  rw [CompleteKeyLampingStandard.contract_iff,determined_iff]

/-- Replace just the reference obligations in the existing BK problem.
    The local implementation, both observers, refinement, and cost bound
    can all be fixed before applying the equivalence. -/
theorem implementation_iff {D : Reports} {B : Implementation L M} {I : Interpretation L M}
    {phys : Observer L M} (rep : ReachableSourceReference.Represents (reader D) ReachableSourceReference.closedInputs o) :
    MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs ↔
      (StableBindings (reader D) ReachableSourceReference.closedInputs ∧ CompleteKeyLampingStandard.EndsAtNeeded D obs ∧
        ReachableSourceReference.ExpansionClosed (reader D)) ∧ SourceTableProblem.Work (reader D) B F ∧
      ∃ sim : Refinement o B phys obs, (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  rw [CompleteKeySpecification.implementation_iff rep,contract_iff]

/-- An optional witness on a graph reached from this very source encoding.
    Its exterior paths may differ by cell. No source normal form, local BK
    labels, or prospective S8S10 decision occurs in the data. -/
structure Corridor (s : Site R P) where
  graph : ActualNet (Boundary (Lambda.Labelled.initLabels (LampingProjection.encode s.term)).erase)
  schemas : List Schema
  trace : GraphTrace (ActualNet.initial _) graph schemas
  pair : LampingRootFanSite.Site graph.net
  paths : Paths graph.net

theorem at_site (s : Site R P) (q : Corridor s) {w : FanJointWitness.Cells}
    (read : R s.term s.state s.positive s.negative xs w)
    (total : ∀ i j, (w i j).isSome = true)
    (aligned : ∀ i j, BindingChoice.binding w i j ↔ passes q.pair q.paths i j)
    (covers : ∀ i j, Covers (outside q.pair q.paths)
      (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index i j) :
    (∀ b, s.allows b ↔ dispatch q.pair = some b) ↔
      ∀ ys z, R s.term s.state s.positive s.negative ys z → (BindingChoice.select z).isSome = true →
        (BindingChoice.binding z false true ↔ passes q.pair q.paths false true) := by
  have anchor := one_table q.pair q.paths total aligned covers
  have answer := LampingFanDispatch.computed (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index
  simp only [show dispatch q.pair = _ from answer,Option.some.injEq,← aligned]
  exact all_histories s read (anchor.trans answer)

/-- One way of discharging a native site's decision obligation by paths on
    the source encoding. Each condition concerns graph routes or actual
    source reports; the structure contains no selected answer. -/
structure Corresponds (s : Site R P) (q : Corridor s) : Prop where
  witness : ∃ xs w, R s.term s.state s.positive s.negative xs w ∧ (∀ i j, (w i j).isSome = true) ∧
    ∀ i j, BindingChoice.binding w i j ↔ passes q.pair q.paths i j
  covers : ∀ i j, Covers (outside q.pair q.paths)
    (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index i j
  stable : ∀ ys z, R s.term s.state s.positive s.negative ys z → (BindingChoice.select z).isSome = true →
    (BindingChoice.binding z false true ↔ passes q.pair q.paths false true)

theorem Corresponds.rule (ok : Corresponds s q) :
    ∃ sc, computeControlPairSchema .fan .fan (q.graph.net.label q.pair.left.val).index
        (q.graph.net.label q.pair.right.val).index = some sc ∧
      ExposureScheduling.OrientedControlSchemaFits sc .fan .fan
        (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index ∧
      ∀ b, s.allows b ↔ LampingFanDispatch.decision sc = some b := by
  obtain ⟨xs,w,read,total,aligned⟩ := ok.witness
  have agree := (at_site s q read total aligned ok.covers).mpr ok.stable
  obtain ⟨a,b,route⟩ := (LampingFanRoutes.crosses_iff
    (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index false false).mpr (Or.inr rfl)
  obtain ⟨sc,selected,orientation⟩ := schema_of_pass q.pair ((visible q.pair q.paths).mp (ok.covers false false a b route))
  exact ⟨sc,selected,orientation,by simpa only [dispatch,selected,Option.bind_some] using agree⟩

/-- This sufficient correspondence is optional. With it, the public contract
    leaves only native terminal observation and conservative progress; the
    needed graph evaluator in the former supplies no native scheduling law. -/
theorem reference (D : Reports) (obs : ReferenceObservation)
    (sites : ∀ s : Site (reader D) ReachableSourceReference.closedInputs, ∃ q : Corridor s, Corresponds s q) :
    Contract D obs ↔ CompleteKeyLampingStandard.EndsAtNeeded D obs ∧ ReachableSourceReference.ExpansionClosed (reader D) := by
  rw [CompleteKeyLampingStandard.contract_iff]
  apply and_iff_right_of_imp
  intro _ s
  obtain ⟨q,ok⟩ := sites s
  obtain ⟨xs,w,read,total,aligned⟩ := ok.witness
  have agree := (at_site s q read total aligned ok.covers).mpr ok.stable
  exact ⟨_,by simpa only [dispatch,LampingFanDispatch.computed,Option.some.injEq] using agree⟩

end S8S10.PortOrigin.LampingReportAgreement
