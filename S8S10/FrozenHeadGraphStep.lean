import S8S10.NativeBindingProbe

namespace S8S10.PortOrigin.FrozenHeadGraphStep

open Lamping
open Lamping.AG
open Lamping.AG.ExposureScheduling
open Lamping.Graph
open Lamping.Lambda (RedexOcc)
open LampingProjection (encode)

private abbrev rootTerm (b x : Lambda.Term) := Lambda.Term.app (.lam b) x

private def rootOcc (b x : Lambda.Term) : RedexOcc (rootTerm b x) :=
  ⟨[],_,rfl,True.intro⟩

/-- Both encodings of a lambda, including one with an unused binder, put its
    principal on its root boundary. -/
private theorem lambda_root (b : Lambda.Term) :
    let f := AG.encode 0 (.lam b)
    ∃ (l : f.N) (p : AG.Port (f.net.label l).sort), f.net.label l = label .lam 0 ∧
      HEq p (.inl () : AG.Port (.op .lam)) ∧ portKind (f.net.label l).sort p = some .lam ∧
      f.net.wire (.inr (.inl (.inl ()))) = .inl ⟨l,p⟩ := by
  dsimp only
  rw [AG.encode]
  by_cases h : free b 0
  · rw [dif_pos h]
    exact ⟨.inl (),.inl (),rfl,HEq.rfl,rfl,rfl⟩
  · rw [dif_neg h]
    exact ⟨.inl (.inl ()),.inl (),rfl,HEq.rfl,rfl,rfl⟩

/-- The path between the principals in the compiled root application only
    crosses the wire joining the application and function fragments. -/
private theorem geometry (b x : Lambda.Term) :
    let graph := AG.ActualNet.initial (rootTerm b x)
    ∃ a : ActualRedexAccess graph.net (.inl ()) (rootOcc b x),
      controlWord graph.net a.connection.edges = [] ∧ a.connection.appIndex = 0 := by
  let fn := AG.encode 0 (.lam b)
  let arg := AG.encode 1 x
  let appPatch := AG.appPatch 0 (.lam b) x
  let pieces := unionNet fn.net arg.net
  let g := plug appPatch pieces
  let app : (AG.encode 0 (rootTerm b x)).N := .inl (.inl ())
  let wire : (AG.encode 0 (rootTerm b x)).W := .inr (.inl (.inl ()))
  obtain ⟨l,p,lab,role,kind,atRoot⟩ := lambda_root b
  let lam : (AG.encode 0 (rootTerm b x)).N := .inr (.inl l)
  have finish : g.wire (.inr (.inr (wire,true))) = .inl ⟨lam,p⟩ :=
    (plugRight_wire appPatch pieces _).trans (congrArg (plugRight appPatch pieces)
      ((union_left fn.net arg.net _).trans (congrArg (fun e => unionEnd fn.net.label arg.net.label (.inl e)) atRoot)))
  let es : List (AG.Endpoint g) := [.inl ⟨app,.inl ()⟩,.inr (.inr (wire,true))]
  have labelled (a : AG.Context) : Labelling g es a a :=
    .cons (LabelledTurn.transparent (g := g) wire false a) (.single _ _)
  have forward : Forward g es := .transparent wire false rfl rfl (.single _)
  let parent : RootAccess g (.inl ()) :=
    ⟨[.inr (.inl (.inl ()))],⟨⟨⟨Context.empty,Context.empty,.single _ _⟩,.single _⟩,rfl,⟨.app,rfl⟩⟩⟩
  let path := parent.val ++ es
  have lastKind : accessKind g path = some .lam := by
    simp only [accessKind,path,parent,es,List.singleton_append,List.getLast?_cons_cons,List.getLast?_singleton,Option.bind_some]
    rw [finish]
    exact kind
  let child : RootAccess g (.inl ()) := ⟨path,⟨⟨⟨Context.empty,Context.empty,
    .cons (LabelledTurn.node (g := g) app appCtx (.inl ()) (.direct (.appFun _))) (labelled _)⟩,
    .node app appCtx (.inl ()) rfl rfl ⟨rfl,Or.inl rfl⟩ forward⟩,rfl,⟨.lam,lastKind⟩⟩⟩
  let rich : ActualRedexAccess g (.inl ()) (rootOcc b x) := {
    connection := {
      app := app, lam := lam, appPort := .inl (), lamPort := p, appIndex := 0, lamIndex := 0,
      appLabel := rfl, lamLabel := lab, appPrincipal := HEq.rfl, lamPrincipal := role,
      edges := es, proper := ⟨⟨Context.empty,Context.empty,labelled _⟩,forward⟩, start := rfl,
      finish := congrArg some ((congrArg (fun e => g.wire e) finish).symm.trans (g.wire.involutive _)).symm,
      emptyWord := rfl }
    parent := parent, child := child, ctx := appCtx, contextPrincipal := HEq.rfl,
    parentWord := rfl, childWord := rfl, parentFinish := rfl, split := rfl }
  exact ⟨rich,rfl,rfl⟩

/-- An initial redex reached along a control-free connection already has an
    executable beta recipe. The fibre is computed from that recipe's site. -/
theorem direct_replay {src dst : Lambda.Term} (closed : Lambda.Closed src)
    (turn : Lambda.BetaAt src p dst)
    (w : ActualRedexAccess (AG.ActualNet.initial src).net (.inl ()) ⟨p,turn.redex⟩)
    (empty : controlWord (AG.ActualNet.initial src).net w.connection.edges = [])
    (index : w.connection.appIndex = level) :
    ∃ g, LampingProjection.FirstExposure src p g [.beta level] ∧
      AG.GraphStep (.beta level) (AG.ActualNet.initial src) g ∧ AG.Matches g.net (.inl ()) dst := by
  suffices labelled : ∀ original : Lambda.Labelled.LTerm, original.erase = src → Lambda.Labelled.INIT original →
      ∃ g, LampingProjection.FirstExposure src p g [.beta level] ∧
        AG.GraphStep (.beta level) (AG.ActualNet.initial src) g ∧ AG.Matches g.net (.inl ()) dst from
    labelled _ (Lambda.Labelled.erase_initLabels src) (Lambda.Labelled.init_is_INIT src)
  intro original same init
  subst src
  let graph := AG.Readback.ExecutableNet.initial original.erase
  let domain := LampingProjection.initial_domain closed
  let occurrence : RedexOcc original.erase := ⟨p,turn.redex⟩
  let a := auxExposureAccess graph domain occurrence
  have empty' : controlWord graph.graph.net a.connection.edges = [] := by
    rw [ActualRedexAccess.connection_edges_unique domain.matching a w]
    exact empty
  have sameApp := (ActualRedexAccess.endpoints_unique domain.matching a w).2.2.1
  have index' : a.connection.appIndex = level := calc
    a.connection.appIndex = (graph.graph.net.label a.connection.app).index :=
      (congrArg (·.index) a.connection.appLabel).symm
    _ = (graph.graph.net.label w.connection.app).index := congrArg (fun n => (graph.graph.net.label n).index) sameApp
    _ = level := (congrArg (·.index) w.connection.appLabel).trans index
  let exposure : FiniteAuxExposure graph (.inl ()) original.erase occurrence AG.initialBoundaryPolarity :=
    ⟨graph,domain,[],.refl _,by simp,empty',.stop graph,rfl,rfl⟩
  have project := exposure.trace.labelled_auxiliary_projection exposure.auxOnly (.inl ()) original
  let given := Lambda.singleContraction turn
  have family := LampingProjection.initial_family turn
  have member : occurrence.val ∈ [p] := List.mem_singleton_self _
  have fiber := exposedBetaFiber_iff_givenSelection exposure init closed project
    (.nil _) rfl given family member
  obtain ⟨_,_,_,_,_,matchesDst⟩ := exposedBetaReplay_givenStage exposure init closed project
    (.nil _) rfl given family member
  have i : exposure.access.connection.appIndex = level := index'
  refine ⟨exposure.betaRecipe.target.graph,⟨occurrence,exposure,rfl,rfl,?_,fun q => (fiber q).trans List.mem_singleton⟩,
    ?_,matchesDst⟩
  · rw [i]
    rfl
  · exact i ▸ exposure.betaRecipe.actual_step

/-- A single level-zero beta on the initial Flatency graph contracts exactly
    the root occurrence and represents the native capture-avoiding substitution. -/
theorem graph_step (ct : (FrozenHeadBeta.source b x).Closed) :
    let src := encode (FrozenHeadBeta.source b x)
    ∃ g, LampingProjection.FirstExposure src [] g [.beta 0] ∧
      AG.GraphStep (.beta 0) (AG.ActualNet.initial src) g ∧
      AG.Matches g.net (.inl ()) (encode (b.instantiate x)) := by
  obtain ⟨access,empty,index⟩ := geometry (encode b) (encode x)
  have turn : Lambda.BetaAt (encode (FrozenHeadBeta.source b x)) [] (encode (b.instantiate x)) :=
    ⟨_,_,rfl,congrArg some (LampingProjection.contract b x).symm⟩
  exact direct_replay ((LampingProjection.index_scoped _ 0).mpr ct) turn access empty index

open FrozenHeadBeta (source initial afterBeta)
open LampingBindingCursor (LexicalLoop)

/-- Graph input, syntax probes and the native binder lookup all concern the
    same residual. A successful binder lookup determines the literal edges of a
    unique Flatency binding loop. -/
structure Agreement (b x : Term) (r : RefState) (g : AG.ActualNet (AG.Boundary (encode (source b x)))) : Prop where
  graphInput : Readback.graphInput? (graphOf r.net) = some (b.instantiate x)
  matching : AG.Matches g.net (.inl ()) (encode (b.instantiate x))
  paths : ∀ p shape,
    (∃ fuel, KeyedRootPaths.probe r.net (fun _ => some ()) fuel (FrozenHeadBindings.cursor Unit b x) p = some shape) ↔
      ∃ access : AG.RootAccess g.net (.inl ()), AG.accessWord g.net access.val = p ∧ AG.Observes g.net access.val shape
  binder : ∀ v owner, NativeBindingProbe.demandedOwner r.net v = some owner ↔
    ∃ es, LexicalLoop g.net (.inl ()) v owner es ∧ ∀ other, LexicalLoop g.net (.inl ()) v owner other → other = es

private theorem agreement (ct : (source b x).Closed) {g : AG.ActualNet (AG.Boundary (encode (source b x)))}
    (matching : AG.Matches g.net (.inl ()) (encode (b.instantiate x))) : Agreement b x (afterBeta b x) g := by
  have read := FrozenHeadSubstitution.graph_input ct
  have cover := (FrozenHeadBindings.paths_iff ct (fun _ => some ()) (by simp) matching).mpr read
  refine ⟨read,matching,LampingTerminalPaths.exact_paths matching cover,?_⟩
  intro v owner
  rw [NativeBindingProbe.after_beta ct,LampingBindingCursor.binding_iff matching]
  exact ⟨fun ⟨es,h⟩ => ⟨es,h,fun _ k => LampingBindingCursor.loop_unique matching k h⟩,
    fun ⟨es,h,_⟩ => ⟨es,h⟩⟩

/-- Keep the actual native endpoint, including its log, for every two-step
    run with an arbitrary oracle or with the public permitted firing relation.
    All later auxiliary rewrites on this very Flatency graph preserve the
    correspondence. No assumption of termination is required on either side. -/
theorem checkpoint (ct : (source b x).Closed) :
    ∃ g, LampingProjection.FirstExposure (encode (source b x)) [] g [.beta 0] ∧
      AG.GraphStep (.beta 0) (AG.ActualNet.initial (encode (source b x))) g ∧
      ∀ {r}, ((∃ o, Schedule.Steps (RefStep o) 2 (initial b x) r) ∨
        Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire (source b x))) 2 (initial b x) r) →
        r = afterBeta b x ∧ Agreement b x r g ∧
          ∀ {h ss}, AG.GraphTrace g h ss → (∀ s ∈ ss, AG.IsCancellation s ∨ AG.IsAction s) → Agreement b x r h := by
  obtain ⟨g,first,fire,matching⟩ := graph_step ct
  let src := encode (source b x)
  have closed : Lambda.Closed src := (LampingProjection.index_scoped _ 0).mpr ct
  have dom := LampingProjection.initial_domain closed
  obtain ⟨flow⟩ := dom.flow
  obtain ⟨levels,zero,⟨balance⟩⟩ := dom.balanced
  obtain ⟨flow'⟩ := fire.flowBalance flow
  obtain ⟨balance'⟩ := fire.indexed_balance balance
  have inputs := fire.rootInputs flow dom.positive balance zero dom.inputs dom.transparent dom.matching
  have transparent := fire.transparency_indexed flow dom.positive balance zero dom.transparent
  refine ⟨g,first,fire,?_⟩
  intro r run
  have same : r = afterBeta b x := by
    rcases run with ⟨o,raw⟩ | permitted
    · obtain ⟨one,two⟩ := FrozenHeadSchedule.reference o ct
      exact (one.two_steps_iff two).mp raw
    · obtain ⟨one,two⟩ := FrozenHeadSchedule.permitted ct
      exact (one.two_steps_iff two).mp permitted
  subst r
  exact ⟨rfl,agreement ct matching,fun tail aux =>
    agreement ct (tail.auxiliary_matches aux flow' dom.positive balance' zero inputs transparent matching)⟩

end S8S10.PortOrigin.FrozenHeadGraphStep
