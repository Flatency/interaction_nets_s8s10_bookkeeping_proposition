import S8S10.LampingCommCriterion
import S8S10.CommHistoryMixedChildren
import S8S10.LampingRootFanBindings
import Lamping.Lamping.ExecutableOrientedSchemaRecipe
import Lamping.Lamping.CancellationAncestor
import Lamping.Lamping.ActionAncestor

namespace S8S10.PortOrigin.LampingFanAncestorChoice

open Lamping Graph AG Readback
open ExposureScheduling (computeControlPairSchema OrientedControlSchemaFits)
open LampingReportAgreement (Corridor)
open ReachableSourceReference (closedInputs)

section
variable {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
variable {g : Graph.Net signature N B W}

private theorem cast_principal {k : Kind} (h : k = .op .fan) :
    HEq (h.symm ▸ Sum.inl () : Port k) (Sum.inl () : Port (.op .fan)) := by
  cases h
  rfl

/-- Both node names and all transparent wire vertices used by the rewrite
    come from the given corridor. Its orientation is the upstream table's. -/
def recipe [DecidableEq N] [DecidableEq W] (p : LampingRootFanSite.Site g)
    (flow : Nonempty (FlowBalance g polarity))
    (fit : OrientedControlSchemaFits sc .fan .fan (g.label p.left.val).index (g.label p.right.val).index) :
    ExplicitRewriteRecipe (ExecutableNet.ofNet g) sc.1 := by
  have left := Sum.inl.inj p.entry
  have right := Sum.inl.inj p.exitPort
  apply ExposureScheduling.executableOrientedSchemaRecipe p.corridor sc flow .fan .fan
  · rw [left]
    exact p.left.property
  · rw [right]
    exact p.right.property
  · rw [left]
    exact ⟨.fan,p.left.property,cast_principal p.left.property⟩
  · rw [right]
    exact ⟨.fan,p.right.property,cast_principal p.right.property⟩
  · simpa only [left,right] using fit

/-- The first fan's level is a finite tree. A crossing at distinct indices
    adds one constructor there, while cancellation returns the same context. -/
theorem equal_iff_slot (route : LampingFanRoutes.Route i j x y a b) :
    i = j ↔ a.get i = b.get i := by
  constructor
  · rintro rfl
    rw [((LampingFanRoutes.ann_route ..).mp route).2]
  · intro same
    apply Classical.byContradiction
    intro apart
    have atLevel := congrArg (fun c : Context => c.get i) ((LampingFanRoutes.route_iff ..).mp route)
    simp only [InitialOffsets.fanAt_get,if_neg apart,← same] at atLevel
    have size := congrArg sizeOf atLevel
    cases x <;> simp [InitialOffsets.mark] at size

/-- Split an actual labelled occurrence once. Looking at one level in the
    two seam contexts suffices to read the fan rule, even on a diagonal arm. -/
theorem passage (p : LampingRootFanSite.Site g) (pre post : List (AG.Endpoint g))
    (path : Labelling g (pre ++ p.segments x y ++ post) a b) :
    let i := (g.label p.left.val).index
    let j := (g.label p.right.val).index
    ∃ c e, LampingAmbientFan.outside p pre post a b x y c e ∧
      LampingFanRoutes.Route i j x y c e ∧
      (computeControlPairSchema .fan .fan i j).bind LampingFanDispatch.decision = some (decide (c.get i = e.get i)) := by
  obtain ⟨c,e,front,route,back⟩ := p.split x y pre post path
  refine ⟨c,e,⟨front,back⟩,route,?_⟩
  rw [LampingFanDispatch.computed]
  exact congrArg some (decide_eq_decide.mpr (equal_iff_slot route))

end

section
variable {B : Type} [FiniteNames B] {source : ExecutableNet B}

/-- For an actual path in the replacement, keep its two outside ends and
    the ordered residual blocks. Reading the old path through the recipe's
    source isomorphism labels it in the original graph with the same contexts. -/
def Ancestors (r : ExplicitRewriteRecipe source schema) (d : Bool) : Prop :=
  let cut := cutFragment r.site.net (pathPartition schema r.InternalWire) r.site.closed
  ∀ (edges : List (AG.Endpoint r.target.graph.net)) (a b : Context) (first last : AG.Endpoint cut),
    Labelling r.target.graph.net edges a b →
    edges.head? = some (plugLeft cut schema.right.net first) →
    edges.getLast? = some (plugLeft cut schema.right.net last) →
    ∃ old : List (AG.Endpoint r.site.net),
      (if d then CancellationResidual r.site edges old else ActionResidual r.site edges old) ∧
      Labelling source.graph.net (old.map r.sourceIso.symm.ends) a b ∧
      old.head? = some (r.site.outsideEnd first) ∧ old.getLast? = some (r.site.outsideEnd last)

private theorem residual_kind (sc : Schema × Bool) (picked : LampingFanDispatch.decision sc = some d) :
    (d = true ∧ IsCancellation sc.1) ∨ (d = false ∧ IsAction sc.1) := by
  obtain ⟨s,rev⟩ := sc
  cases s with
  | fanCancel i => exact Or.inl ⟨(Option.some.inj picked).symm,.fan i⟩
  | fanAction op i j lt =>
    cases op <;> first | exact Or.inr ⟨(Option.some.inj picked).symm,.fan _ i j lt⟩ | contradiction
  | _ => contradiction

theorem ancestors (r : ExplicitRewriteRecipe source sc.1) (picked : LampingFanDispatch.decision sc = some d) :
    Ancestors r d := by
  intro edges a b first last labels head finish
  rcases residual_kind sc picked with ⟨rfl,cancels⟩ | ⟨rfl,acts⟩
  · obtain ⟨old,blocks,path,start,stop⟩ := r.site.cancellation_ancestor cancels labels first last head finish
    exact ⟨old,blocks,r.sourceIso.symm.labelling path,start,stop⟩
  · obtain ⟨old,blocks,path,start,stop⟩ := r.site.action_ancestor acts labels first last head finish
    exact ⟨old,blocks,r.sourceIso.symm.labelling path,start,stop⟩

end

/-- A certified site fires on its existing finite projection. The particular
    target is computed from the observed corridor for any carrier equality
    algorithms supplied for that graph. -/
def Realizes (s : SourceDecisionView.Site R A) (q : Corridor s) : Prop :=
  let i := (q.graph.net.label q.pair.left.val).index
  let j := (q.graph.net.label q.pair.right.val).index
  ∃ sc, ∃ fit : OrientedControlSchemaFits sc .fan .fan i j,
    computeControlPairSchema .fan .fan i j = some sc ∧
    (∀ d, s.allows d ↔ LampingFanDispatch.decision sc = some d) ∧
    ∀ [DecidableEq q.graph.Node] [DecidableEq q.graph.Wire],
      let r := recipe q.pair (initial_trace_flowBalance _ _ _ q.trace) fit
      GraphStep sc.1 q.graph r.target.graph ∧
      GraphTrace (LampingReferenceFactor.initial s.term) r.target.graph (q.schemas ++ [sc.1]) ∧
      ∀ d, s.allows d → Ancestors r d

private theorem realize (s : SourceDecisionView.Site R A) (q : Corridor s)
    (selected : ∃ sc, computeControlPairSchema .fan .fan (q.graph.net.label q.pair.left.val).index
        (q.graph.net.label q.pair.right.val).index = some sc ∧
      OrientedControlSchemaFits sc .fan .fan
        (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index ∧
      ∀ d, s.allows d ↔ LampingFanDispatch.decision sc = some d) : Realizes s q := by
  obtain ⟨sc,selected,fit,answer⟩ := selected
  refine ⟨sc,fit,selected,answer,?_⟩
  intro nodeEq wireEq
  let r := recipe q.pair (initial_trace_flowBalance _ _ _ q.trace) fit
  exact ⟨r.actual_step,q.trace.trans (.single r.actual_step),fun d yes => ancestors r ((answer d).mp yes)⟩

/-- A realizing corridor at each native contact suffices for graph coverage
    from every upstream prefix, including prefixes other than the corridor's. -/
theorem graph_coverage (P : CompletePortLamping.PortMap)
    (sites : ∀ s : SourceDecisionView.Site (LampingCommCriterion.reader P) closedInputs,
      ∃ q : Corridor s, Realizes s q) : LampingCommCriterion.GraphCoverage P := by
  intro s g schemas pre
  obtain ⟨q,sc,_,selected,agree,_⟩ := sites s
  have pick := LampingFanDispatch.computed (q.graph.net.label q.pair.left.val).index
    (q.graph.net.label q.pair.right.val).index
  rw [selected,Option.bind_some] at pick
  exact (LampingCommCriterion.graph_answer_iff s pre).mpr ⟨_,(agree _).mpr pick⟩

/-- For any labelled occurrence, compare the finite level at the two seams
    with the native reports at this site. Agreement is equivalent to realizing
    the site by the displayed graph step with its full path ancestors. -/
theorem at_passage (s : SourceDecisionView.Site R A) (q : Corridor s)
    (pre post : List (AG.Endpoint q.graph.net))
    (path : Labelling q.graph.net (pre ++ q.pair.segments x y ++ post) a b) :
    let i := (q.graph.net.label q.pair.left.val).index
    let j := (q.graph.net.label q.pair.right.val).index
    ∃ c e, LampingAmbientFan.outside q.pair pre post a b x y c e ∧
      LampingFanRoutes.Route i j x y c e ∧
      (Realizes s q ↔ ∀ d, s.allows d ↔ decide (c.get i = e.get i) = d) := by
  obtain ⟨c,e,outside,route,pick⟩ := passage q.pair pre post path
  let test : LampingReportAgreement.Paths q.graph.net := fun _ _ _ _ _ _ => True
  have seen : LampingReportAgreement.passes q.pair test x y := ⟨pre,post,a,b,trivial,path⟩
  obtain ⟨sc,selected,fit⟩ := LampingReportAgreement.schema_of_pass q.pair seen
  rw [selected,Option.bind_some] at pick
  refine ⟨c,e,outside,route,⟨?_,?_⟩⟩
  · rintro ⟨actual,_,found,agree,_⟩ d
    cases Option.some.inj (found.symm.trans selected)
    simpa only [pick,Option.some.injEq] using agree d
  · intro agree
    exact realize s q ⟨sc,selected,fit,fun d => by simpa only [pick,Option.some.injEq] using agree d⟩

/-- The existing raw-report conditions now give a physical rewrite and its
    inverse path witnesses on that same projection, including either COMM orientation. -/
theorem corridor_rule (s : SourceDecisionView.Site (LampingCommCriterion.reader P) closedInputs) (q : Corridor s)
    (anchor : ∃ xs w, CompleteKeyReference.reader (CommRowSourceHistory.reports P)
      s.term s.state s.positive s.negative xs w ∧ (∀ i j, (w i j).isSome = true) ∧
        ∀ i j, BindingChoice.binding w i j ↔ LampingReportAgreement.passes q.pair q.paths i j)
    (covers : ∀ i j, LampingContextCoverage.Covers (LampingReportAgreement.outside q.pair q.paths)
      (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index i j)
    (cross : ∀ ys z, CompleteKeyReference.reader (CommRowSourceHistory.reports P)
      s.term s.state s.positive s.negative ys z → ∀ i j, i ≠ j → BindingChoice.binding z i j →
        LampingReportAgreement.passes q.pair q.paths i j) :
    Realizes s q :=
  realize s q (LampingCommCriterion.corridor_rule s q anchor covers cross)

private theorem cell_of_loop {N B W : Type} [FiniteNames N] [FiniteNames B] [FiniteNames W]
    {g : Graph.Net signature N B W} {pair : LampingRootFanSite.Site g} {ports : CompletePortLamping.Ports}
    {m : Development.Marked} {root : B}
    (matching : Matches g root (LampingProjection.encode m.erase))
    (loop : LampingRootFanBindings.Witness pair root i j v owner)
    (pos : ports.positive i = some left) (neg : ports.negative j = some right)
    (l : left v owner = true) (r : right v owner = true) :
    BindingChoice.binding (CompletePortLamping.table m (CompletePortLamping.lexical m) ports) i j := by
  have lexical := (LampingBindingCursor.binding_iff matching).mpr ⟨_,loop.choose_spec.1⟩
  have hit : ProducerShellExamples.cell m ports i j = some true := by
    simp [ProducerShellExamples.cell,pos,neg,(ProducerShellExamples.wire_iff.mpr ⟨v,owner,lexical,l,r⟩)]
  rw [← ProducerShellExamples.cell_exact] at hit
  obtain ⟨rows,found,nonempty⟩ := Option.map_eq_some_iff.mp hit
  simpa only [BindingChoice.binding,found,Option.any_some] using nonempty

/-- The raw evidence can be partial. A single rooted lexical loop through
    crossed branches of this very corridor excludes ANN for the confirmed
    native reader, even if the other cells have not returned answers. -/
theorem crossing_excludes_ann (s : SourceDecisionView.Site (LampingCommCriterion.reader P) closedInputs)
    (q : Corridor s) (named : CompleteMeetingKeys.key s.term s.state s.positive s.negative = some key)
    (read : CommRowSourceHistory.Reads P s.term s.state.initialNet key xs m ports)
    (matching : Matches q.graph.net (.inl ()) (LampingProjection.encode m.erase))
    (loop : LampingRootFanBindings.Witness q.pair (.inl ()) i j v owner) (off : i ≠ j)
    (pos : ports.positive i = some left) (neg : ports.negative j = some right)
    (l : left v owner = true) (r : right v owner = true) :
    ¬ s.allows true ∧ (q.graph.net.label q.pair.left.val).index ≠ (q.graph.net.label q.pair.right.val).index := by
  have edge := cell_of_loop matching loop pos neg l r
  have raw := (CommRowSourceHistory.lexical_iff (P := P) s.allowed).mpr ⟨m,ports,read,rfl⟩
  have support := LampingRootFanBindings.supported loop
  refine ⟨fun ann => (BindingReportSupport.ann_iff.mp ((CompleteKeyDecisions.at_key named).mp ann)).2
    ⟨xs,_,raw,i,j,off,edge⟩,?_⟩
  intro same
  simp [same,Patch.supports_ann,off] at support

/-- Once the native report is ready, that one independently admitted loop
    gives a positive COMM decision and the actual graph rewrite. No coverage
    of the other three cells by this physical corridor is used. -/
theorem crossing_rule (s : SourceDecisionView.Site (LampingCommCriterion.reader P) closedInputs)
    (q : Corridor s) (named : CompleteMeetingKeys.key s.term s.state s.positive s.negative = some key)
    (read : CommRowSourceHistory.Reads P s.term s.state.initialNet key xs m ports)
    (ready : LampingReportAgreement.Ready (CompletePortLamping.table m (CompletePortLamping.lexical m) ports))
    (matching : Matches q.graph.net (.inl ()) (LampingProjection.encode m.erase))
    (loop : LampingRootFanBindings.Witness q.pair (.inl ()) i j v owner) (off : i ≠ j)
    (pos : ports.positive i = some left) (neg : ports.negative j = some right)
    (l : left v owner = true) (r : right v owner = true) : s.allows false ∧ Realizes s q := by
  let w := CompletePortLamping.table m (CompletePortLamping.lexical m) ports
  have raw : CommRowSourceHistory.reports P s.term s.state.initialNet key xs w :=
    (CommRowSourceHistory.lexical_iff s.allowed).mpr ⟨m,ports,read,rfl⟩
  have edge := cell_of_loop matching loop pos neg l r
  obtain ⟨ann,apart⟩ := crossing_excludes_ann s q named read matching loop off pos neg l r
  obtain ⟨d,chosen⟩ := Option.isSome_iff_exists.mp ((LampingReportAgreement.ready_iff w).mp ready)
  have picked : BindingChoice.select w = some false := by
    cases d with
    | false => exact chosen
    | true =>
      have supports := (((BindingChoice.select_eq_some_iff w true).mp chosen).2 true).mpr rfl i j
      exact (off (by simpa [Patch.supports_ann] using supports.mpr edge)).elim
  have yes : s.allows false := (CompleteKeyDecisions.at_key named).mpr
    (BindingReportSupport.comm_iff.mpr ⟨xs,w,raw,picked⟩)
  obtain ⟨a,b,route⟩ := (LampingFanRoutes.native_support ..).mp (LampingRootFanBindings.supported loop)
  let test : LampingReportAgreement.Paths q.graph.net := fun _ _ _ _ _ _ => True
  have seen : LampingReportAgreement.passes q.pair test i j := ⟨[],[],a,b,trivial,
    LampingAmbientFan.plug q.pair ⟨.single _ _,.single _ _⟩ route⟩
  obtain ⟨sc,computed,fit⟩ := LampingReportAgreement.schema_of_pass q.pair seen
  have decision := LampingFanDispatch.computed (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index
  rw [computed] at decision
  have comm : LampingFanDispatch.decision sc = some false := by simpa only [Option.bind_some,decide_eq_false apart] using decision
  refine ⟨yes,realize s q ⟨sc,computed,fit,?_⟩⟩
  intro bit
  cases bit <;> simp [comm,yes,ann]

namespace Mixed

open GroupedSelfLive (src meeting)
open GroupedSelfBlocked (stop p n)

/-- The six native moves up to this contact contain no earlier fan choice. -/
def root : SourceDecisionView.Site (LampingCommCriterion.reader OmegaCommHistories.base) closedInputs :=
  ⟨GroupedSelfLive.place,src,GroupedSelfLive.closed,meeting.past.reverse,meeting,20,25,
    GroupedSelfLive.legal _,GroupedSelfLive.live⟩

/-- Both child pairs are reached by the confirmed COMM at the mixed parent. -/
def child (branch : Bool) : SourceDecisionView.Site (LampingCommCriterion.reader OmegaCommHistories.base) closedInputs :=
  ⟨GroupedSelfLive.place,src,GroupedSelfLive.closed,_,stop,p branch,n branch,
    GroupedSelfBlocked.path_if _ ((CommHistoryCompatibility.mixed_confirmed false).mpr rfl),
    GroupedSelfBlocked.live branch⟩

/-- At the mixed parent, every proposed physical corridor can be tested with
    one labelled passage. Its measured level must change. At either child the
    same test demands preservation. The native facts come from their actual
    six- and thirty-one-step prefixes. -/
theorem parent_and_children :
    (∀ (q : Corridor root) {pre post x y a b},
      Labelling q.graph.net (pre ++ q.pair.segments x y ++ post) a b →
      ∃ c e, LampingAmbientFan.outside q.pair pre post a b x y c e ∧
        LampingFanRoutes.Route (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index x y c e ∧
        (Realizes root q ↔ c.get (q.graph.net.label q.pair.left.val).index ≠ e.get (q.graph.net.label q.pair.left.val).index)) ∧
    ∀ branch (q : Corridor (child branch)) {pre post x y a b},
      Labelling q.graph.net (pre ++ q.pair.segments x y ++ post) a b →
      ∃ c e, LampingAmbientFan.outside q.pair pre post a b x y c e ∧
        LampingFanRoutes.Route (q.graph.net.label q.pair.left.val).index (q.graph.net.label q.pair.right.val).index x y c e ∧
        (Realizes (child branch) q ↔ c.get (q.graph.net.label q.pair.left.val).index = e.get (q.graph.net.label q.pair.left.val).index) := by
  constructor
  · intro q pre post x y a b path
    obtain ⟨c,e,boundary,route,criterion⟩ := at_passage root q pre post path
    refine ⟨c,e,boundary,route,criterion.trans ?_⟩
    have answer (d : Bool) : root.allows d ↔ d = false := CommHistoryCompatibility.mixed_confirmed d
    simp only [answer]
    constructor
    · intro agree
      exact of_decide_eq_false ((agree false).mp rfl)
    · intro apart d
      simp [apart,eq_comm]
  · intro branch q pre post x y a b path
    obtain ⟨c,e,boundary,route,criterion⟩ := at_passage (child branch) q pre post path
    refine ⟨c,e,boundary,route,criterion.trans ?_⟩
    have answer (d : Bool) : (child branch).allows d ↔ d = true := CommHistoryMixedChildren.at_child branch d
    simp only [answer]
    constructor
    · intro agree
      exact of_decide_eq_true ((agree true).mp rfl)
    · intro same d
      simp [same,eq_comm]

end Mixed

end S8S10.PortOrigin.LampingFanAncestorChoice
