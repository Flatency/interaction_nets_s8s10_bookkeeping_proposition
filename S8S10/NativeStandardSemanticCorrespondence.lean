import S8S10.LampingNeededExpansion
import S8S10.FrozenHeadGraphStep
import S8S10.NativeFirstBetaProgress
import S8S10.CompiledForkBeta

namespace S8S10.PortOrigin.NativeStandardSemanticCorrespondence

open Lamping
open Lamping.AG (ActualNet Boundary Matches)
open Lamping.AG.Readback (ExecutableNet NeededGraphState)
open Lamping.AG.ExposureScheduling (FiniteAuxExposure)
open LampingProjection (encode)
open LampingNeededExpansion (start start_term advance)
open Schedule (Trace Steps Terminal)
open Compiler (Builder emit SyntaxAt ContainsBuilder)
open DemandSkeletonRead (socket)
open CompiledSiteNames (termIndex treeIndex)

private theorem restrict_builder (large : ContainsBuilder g u) (sub : Compiler.CompiledForks.Extends s u) :
    ContainsBuilder g s := ⟨fun v h => large.nodes v (sub.nodes h),fun w h => large.wires w (sub.wires h)⟩

private theorem lambda_header (inside : ContainsBuilder g (emit A path sink s (.lam b)).1) :
    g.HasWire sink (.port s.next 0) := by
  let st := (s.cell .lam).link sink (.port s.next 0)
  have under := restrict_builder inside (Compiler.CompiledForks.bind_extends ..)
  have header : ContainsBuilder g st := restrict_builder under (Compiler.CompiledForks.emit_extends _ _ _ _ b)
  exact header.wires (sink,.port s.next 0) List.mem_cons_self

private theorem tree_tag (tr : Compiler.BinderUsePartition.Tree α) (p : List Bool) (branch : Bool)
    (hit : (treeIndex tr).read (p,branch) = some (n,tag)) : tag = .dupNeg ∨ tag = .eraNeg := by
  induction tr generalizing p with
  | erase => cases p <;> cases branch <;> cases hit; exact .inr rfl
  | leaf => cases hit
  | fork _ l r hl hr =>
    cases p with
    | nil => cases branch <;> cases hit; exact .inl rfl
    | cons d p => cases d <;> first | exact hl p hit | exact hr p hit

private theorem app_children {active : Bool} (reg : FanNativeWires.Regular g) (syn : SyntaxAt g env sink (.app f x))
    (wire : g.HasWire sink (.port n (if active then 2 else 0))) :
    SyntaxAt g env (.port n (if active then 0 else 2)) f ∧ SyntaxAt g env (.port n 1) x := by
  cases syn <;> rename_i tag link fn arg <;>
    obtain ⟨rfl,slot⟩ := Endpoint.port.inj (unique_mate reg.unique wire link) <;>
    cases active <;> first | exact ⟨fn,arg⟩ | contradiction

private theorem locate_app (t : Term) (A : Placement) (path addr : List Branch) (sink : Endpoint) (s : Builder)
    (role : CompiledSiteNames.Role) (reg : FanNativeWires.Regular g)
    (inside : ContainsBuilder g (emit A path sink s t).1) (syn : SyntaxAt g env sink t)
    (hit : (termIndex A path sink s t).read (addr,role) = some (n,tag)) (app : tag = .app ∨ tag = .lapp) :
    ∃ f x lex, role = .syntax ∧ Source.subtermAt t addr = some (.app f x) ∧
      SyntaxAt g lex (socket tag n 0) f ∧ SyntaxAt g lex (.port n 1) x ∧
      ∀ b, f = .lam b → ∃ i, (termIndex A path sink s t).read (addr ++ [.fn],.syntax) = some (i,.lam) ∧
        g.HasWire (socket tag n 0) (.port i 0) := by
  induction t generalizing path addr sink s env with
  | var => cases hit
  | lam b ih =>
    cases addr with
    | nil =>
      cases role with
      | «syntax» => cases hit; rcases app with bad|bad <;> cases bad
      | eraser route | fork route =>
        have bad := tree_tag _ route _ hit
        rcases bad with rfl|rfl <;> rcases app with bad|bad <;> cases bad
    | cons br addr =>
      cases br with
      | fn | arg => cases hit
      | body =>
        have part := restrict_builder inside (Compiler.CompiledForks.bind_extends ..)
        cases syn with
        | lam _ wire body =>
          obtain ⟨rfl,_⟩ := Endpoint.port.inj (unique_mate reg.unique wire (lambda_header inside))
          exact ih _ addr _ _ part body hit
  | app f x ihf ihx =>
    let active := A path
    let kind := if active then Tag.app else .lapp
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let st := (s.cell kind).link sink (.port s.next (if active then 2 else 0))
    let left := (emit A (path ++ [.fn]) fn st f).1
    have within : ContainsBuilder g left := restrict_builder inside (Compiler.CompiledForks.emit_extends _ _ _ _ x)
    have header : ContainsBuilder g st := restrict_builder within (Compiler.CompiledForks.emit_extends _ _ _ _ f)
    have wire := header.wires (sink,.port s.next (if active then 2 else 0)) List.mem_cons_self
    obtain ⟨lf,rt⟩ := app_children reg syn wire
    cases addr with
    | nil =>
      cases role <;> try cases hit
      subst_vars
      have eq : socket kind s.next 0 = fn := by cases h : active <;> simp [kind,fn,h,socket,AffineAdminPatch.syntaxSlot]
      refine ⟨f,x,env,rfl,rfl,eq ▸ lf,rt,?_⟩
      rintro b rfl
      exact ⟨st.next,rfl,eq ▸ lambda_header within⟩
    | cons br addr =>
      cases br with
      | body => cases hit
      | fn => exact ihf _ addr fn st within lf hit
      | arg => exact ihx _ addr _ left inside rt hit

private theorem lambda_of_path (reg : FanNativeWires.Regular g) (head : (i,.lam) ∈ g.nodes)
    (connected : DemandWirePaths.Path g e (.port i 0)) (part : SyntaxAt g env e f) : ∃ b, f = .lam b := by
  have only {k t j} (other : (j,t) ∈ g.nodes) (ordinary : AffineAdminPatch.unary t = false)
      (w : g.HasWire e (.port j k)) : i = j ∧ 0 = k :=
    Endpoint.port.inj (connected.unique_visible reg (.wire w)
      ((DemandSkeletonPaths.OrdinaryEnd.port head rfl 0).visible reg)
      ((DemandSkeletonPaths.OrdinaryEnd.port other ordinary k).visible reg))
  cases part with
  | var _ _ owner path =>
    cases path with
    | direct w => have bad := (only owner rfl w).2; contradiction
    | via w branch fan _ => rcases branch with rfl|rfl <;> have bad := (only fan rfl w).2 <;> contradiction
  | lam => exact ⟨_,rfl⟩
  | app tag w _ _ => have bad := (only tag rfl w).2; contradiction
  | lapp tag w _ _ =>
    obtain ⟨rfl,_⟩ := only tag rfl w
    cases reg.tag_eq head tag

private theorem compiled_beta (ct : t.Closed)
    (sim : DemandSkeletonRead.Simulation g (compileRoot A t) name)
    (cut : ActiveAt nativeSignature g i j .lam .app) :
    ∃ addr tag body x, CompiledSiteNames.seed A t (name j) tag = some (.site addr .syntax) ∧
      CompiledSiteNames.resolve A t (.site (addr ++ [.fn]) .syntax) = some (name i,.lam) ∧
      Source.subtermAt t addr = some (.app (.lam body) x) ∧
      ∃ lex, SyntaxAt (compileRoot A t) (name i :: lex) (.port (name i) 2) body ∧
        SyntaxAt (compileRoot A t) lex (.port (name j) 1) x := by
  obtain ⟨oldLam,lam,la⟩ := sim.node cut.2.1 rfl
  obtain rfl : oldLam = .lam := by cases oldLam <;> first | rfl | contradiction
  obtain ⟨oldApp,app,ap⟩ := sim.node cut.2.2.1 rfl
  have kind : oldApp = .app ∨ oldApp = .lapp := by cases oldApp <;> first | exact .inl rfl | exact .inr rfl | contradiction
  have connected : DemandWirePaths.Path (compileRoot A t) (socket oldApp (name j) 0) (.port (name i) 0) :=
    sim.paths (.port cut.2.2.1 app rfl ap 0) (.port cut.2.1 lam rfl rfl 0) (.wire cut.2.2.2.2.2.symm)
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A t ct)
  have contained : ContainsBuilder (compileRoot A t)
      (emit A [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ t).1 :=
    ⟨fun _ h => List.mem_reverse.mpr h,fun _ h => .inl (List.mem_reverse.mpr h)⟩
  obtain ⟨key,hit⟩ := CompiledSiteNames.seed_total app
  have index := CompiledSiteNames.seed_resolves hit
  cases key with
  | root =>
    have bad : oldApp = .nfrcNeg := congrArg Prod.snd (Option.some.inj index).symm
    rcases kind with rfl|rfl <;> cases bad
  | site addr role =>
    obtain ⟨f,x,env,rfl,loc,part,operand,under⟩ :=
      locate_app t A [] addr _ _ role reg contained (Compiler.compileRoot_syntax A t ct) index kind
    obtain ⟨b,rfl⟩ := lambda_of_path reg lam connected part
    obtain ⟨original,found,wire⟩ := under b rfl
    cases part with
    | lam node ink child =>
      obtain ⟨rfl,_⟩ := Endpoint.port.inj (unique_mate reg.unique ink wire)
      have eq := connected.unique_visible reg (.wire wire)
        ((DemandSkeletonPaths.OrdinaryEnd.port lam rfl 0).visible reg)
        ((DemandSkeletonPaths.OrdinaryEnd.port node rfl 0).visible reg)
      have same := (Endpoint.port.inj eq).1
      exact ⟨addr,oldApp,b,x,hit,same ▸ found,loc,env,by simpa only [same] using child,operand⟩

/-- The LAM and APP of the first native beta are the two compiled nodes of one
    source redex. The Flatency trace contracts exactly that occurrence. The
    actual native residual joins the identified argument/binder and body/result
    sockets throughout the surrounding compilation. -/
theorem first_physical_site (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩)
    (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩) :
    ∃ cut tag b x next, ∃ (target : ActualNet (Boundary (encode t))) (schemas : List AG.Schema),
      CompiledSiteNames.seed A t (DemandSkeletonCuts.names r.past f.negativeId) tag = some (.site cut .syntax) ∧
      CompiledSiteNames.resolve A t (.site (cut ++ [.fn]) .syntax) =
        some (DemandSkeletonCuts.names r.past f.positiveId,.lam) ∧
      Source.subtermAt t cut = some (.app (.lam b) x) ∧
      FiniteSourceHistory.step (FiniteSourceHistory.initial t) cut = some next ∧
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) target schemas ∧
      AG.GraphTrace (ActualNet.initial (encode t)) target schemas ∧ Matches target.net (.inl ()) (encode next.erase) ∧
      (∃ lex, SyntaxAt (compileRoot A t) (DemandSkeletonCuts.names r.past f.positiveId :: lex)
          (.port (DemandSkeletonCuts.names r.past f.positiveId) 2) b ∧
        SyntaxAt (compileRoot A t) lex (.port (DemandSkeletonCuts.names r.past f.negativeId) 1) x) ∧
      ∀ visible, DemandSkeletonCuts.Admits u.net (DemandSkeletonCuts.names r.past) visible ↔
        ∃ argument result, DemandSkeletonCuts.Admits (compileRoot A t) id
          (NativeFirstBetaProgress.spliceColors (DemandSkeletonCuts.names r.past f.positiveId)
            (DemandSkeletonCuts.names r.past f.negativeId) argument result visible) := by
  have residual := NativeFirstBetaProgress.first_beta_splice ct pre noBeta edge beta
  have wf := compileRoot_wellFormed A t ct
  have shape := fun f mem => NormalInputReadback.preserves _ ((NativeFirstBetaProgress.before_beta ct pre noBeta).1 f mem)
  have inv := DemandSkeletonInventory.trace pre wf shape (DemandSkeletonInventory.named_initial _)
  have sim := DemandSkeletonTransport.simulation (reference_compiled_wellFormed ct pre.steps) wf
    ⟨inv.right,inv.left,fun k t => (inv.occurs k t).symm⟩ (fun col => (DemandSkeletonTransport.cuts_trace pre wf shape col).symm)
  have key {i tag} (live : DemandSkeletonInventory.Visible r.net i tag) :
      DemandSkeletonTransport.byName (compileRoot A t) id (DemandSkeletonCuts.names r.past i) =
        DemandSkeletonCuts.names r.past i := by
    obtain ⟨n,exists_,eq,_⟩ := inv.backward live
    have h : ∃ m, (∃ k, DemandSkeletonInventory.Visible (compileRoot A t) m k) ∧ id m = DemandSkeletonCuts.names r.past i :=
      ⟨n,⟨tag,exists_⟩,eq⟩
    rw [DemandSkeletonTransport.byName,dif_pos h]
    exact h.choose_spec.2
  cases edge with
  | @fire i j a k _ hit _ =>
    obtain rfl : a = .lam := congrArg Action.positive beta
    obtain rfl : k = .app := congrArg Action.negative beta
    obtain ⟨cut,tag,b,x,app,lam,red,lex,body,operand⟩ := compiled_beta ct sim hit
    have ak := key (tag := .app) ⟨.app,hit.2.2.1,rfl,rfl⟩
    have lk := key (tag := .lam) ⟨.lam,hit.2.1,rfl,rfl⟩
    have sub := (CompiledForkBeta.initial_subtree t cut).trans (congrArg (Option.map (CompiledForkBeta.stamp cut)) red)
    obtain ⟨next,legal⟩ := CompiledForkBeta.step_here sub
    obtain ⟨target,schemas,exactCut,trace,matching⟩ := LampingProjection.realize_first ct legal
    exact ⟨cut,tag,b,x,next,target,schemas,ak ▸ app,lk ▸ lam,red,legal,exactCut,trace,matching,
      ⟨lex,lk ▸ body,ak ▸ operand⟩,residual⟩

private theorem environment_nodup (syntax_ : SyntaxAt g env input term) : env.Nodup := by
  induction syntax_ with
  | var distinct _ _ _ => exact distinct
  | lam _ _ _ child => exact (List.nodup_cons.mp child).2
  | app _ _ _ _ fn _ | lapp _ _ _ _ fn _ => exact fn

/-- An arbitrary first beta whose operand is a variable may occur under any
    number of enclosing binders. Find its outer lexical lambda in the input
    and read this binder at every surviving substituted use in the residual. -/
theorem first_variable_operand (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩)
    (app : CompiledSiteNames.seed A t (DemandSkeletonCuts.names r.past f.negativeId) tag = some (.site p .syntax))
    (operand : Source.subtermAt t p = some (.app (.lam b) (.var k))) :
    ∃ owner, (owner,Tag.lam) ∈ (compileRoot A t).nodes ∧
      Compiler.BinderReadPath (compileRoot A t) (.port (DemandSkeletonCuts.names r.past f.negativeId) 1) (.port owner 1) ∧
      ∀ {n a slot}, (n,a) ∈ (compileRoot A t).nodes → AffineAdminPatch.unary a = false →
        n ≠ DemandSkeletonCuts.names r.past f.positiveId → n ≠ DemandSkeletonCuts.names r.past f.negativeId →
        Compiler.BinderReadPath (compileRoot A t) (socket a n slot) (.port (DemandSkeletonCuts.names r.past f.positiveId) 1) →
        ∃ sink tag' owner', (sink,tag') ∈ u.net.nodes ∧ (owner',Tag.lam) ∈ u.net.nodes ∧
          DemandSkeletonCuts.names r.past sink = n ∧ DemandSkeletonCuts.names r.past owner' = owner ∧
          AffineAdminPatch.syntaxTag tag' = AffineAdminPatch.syntaxTag a ∧
          ∀ (env : List Nat) (i : Fin env.length), env.finIdxOf? owner' = some i →
            DemandTransparentRead.ReadsAt u.net env (socket tag' sink slot) (.var i.val) := by
  obtain ⟨cut,kind,body,x,_,_,_,key,_,src,_,_,_,_,⟨lex,bod,arg⟩,_⟩ := first_physical_site ct pre noBeta edge beta
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A t ct)
  obtain rfl := reg.tag_eq (CompiledSiteNames.seed_domain.mp ⟨_,app⟩) (CompiledSiteNames.seed_domain.mp ⟨_,key⟩)
  cases Option.some.inj (app.symm.trans key)
  cases Option.some.inj (src.symm.trans operand)
  cases arg with
  | @var _ _ _ owner _ lookup alive link =>
    obtain ⟨i,atI⟩ := List.getElem?_eq_some_iff.mp lookup
    have member : owner ∈ lex := atI ▸ List.getElem_mem i
    have safe : owner ≠ DemandSkeletonCuts.names r.past f.positiveId :=
      fun eq => (List.nodup_cons.mp (environment_nodup bod)).1 (eq ▸ member)
    exact ⟨owner,alive,link,fun old ordinary lam app use =>
      NativeFirstBetaProgress.substituted_binding ct pre noBeta edge beta old ordinary ⟨lam,app⟩ alive safe use link⟩

private theorem next_exposes {original : Lambda.Labelled.LTerm} [DecidableEq (Boundary original.erase)]
    (s : NeededGraphState original) (init : Lambda.Labelled.INIT original)
    (closed : Lambda.Closed original.erase) (hit : Lambda.loRedex s.term = some p) :
    ∃ exposed : FiniteAuxExposure s.graph (.inl ()) s.term ⟨p,Lambda.loRedex_sound hit⟩
      AG.initialBoundaryPolarity, (s.nextOfLO init closed hit).val.graph = exposed.betaRecipe.target := by
  unfold NeededGraphState.nextOfLO
  exact ⟨_,rfl⟩

private theorem initial_fiber {original : Lambda.Labelled.LTerm} [DecidableEq (Boundary original.erase)]
    (init : Lambda.Labelled.INIT original) (closed : Lambda.Closed original.erase)
    {src dst : Lambda.Term} (same : src = original.erase) (r : Lambda.RedexOcc src)
    (turn : Lambda.BetaAt src r.val dst)
    (exposed : FiniteAuxExposure (ExecutableNet.initial original.erase) (.inl ()) src r
      AG.initialBoundaryPolarity) :
    (∀ q, q ∈ exposed.betaRecipe.site.betaSyntaxFiber (.inl ()) src ↔ q = r.val) ∧
      AG.GraphTrace (ActualNet.initial original.erase) exposed.betaRecipe.target.graph
        (exposed.schemas ++ [.beta exposed.access.connection.appIndex]) ∧
      Matches exposed.betaRecipe.target.graph.net (.inl ()) dst := by
  subst src
  let given := Lambda.singleContraction turn
  have projected := exposed.trace.labelled_auxiliary_projection exposed.auxOnly (.inl ()) original
  have family := LampingProjection.initial_family turn
  have selected : r.val ∈ [r.val] := List.mem_singleton_self _
  have fiber := AG.ExposureScheduling.exposedBetaFiber_iff_givenSelection exposed init closed
    projected (.nil _) rfl given family selected
  obtain ⟨_,_,event,_,_,matching⟩ := AG.ExposureScheduling.exposedBetaReplay_givenStage
    exposed init closed projected (.nil _) rfl given family selected
  exact ⟨fun q => (fiber q).trans List.mem_singleton,(projected.snoc_event event).graph_trace,matching⟩

/-- The first round of the actual needed evaluator fires precisely the selected
    source occurrence. The contractum can contain arbitrary remaining redexes. -/
theorem first_round_site (ct : t.Closed) (has : Lambda.HasNF (encode t))
    (step : t.nextBeta = some u) (hit : Lambda.loRedex (LampingNeededExpansion.start ct has).term = some p) :
    ∃ exposed : FiniteAuxExposure (LampingNeededExpansion.start ct has).graph (.inl ())
      (LampingNeededExpansion.start ct has).term ⟨p,Lambda.loRedex_sound hit⟩ AG.initialBoundaryPolarity,
      (advance ct (LampingNeededExpansion.start ct has) hit).graph = exposed.betaRecipe.target ∧
      (∀ q, q ∈ exposed.betaRecipe.site.betaSyntaxFiber (.inl ()) (LampingNeededExpansion.start ct has).term ↔ q = p) ∧
      AG.GraphTrace (LampingNeededExpansion.start ct has).graph.graph (advance ct (LampingNeededExpansion.start ct has) hit).graph.graph
        (exposed.schemas ++ [.beta exposed.access.connection.appIndex]) ∧
    Matches (advance ct (LampingNeededExpansion.start ct has) hit).graph.graph.net (.inl ()) (encode u) ∧
      (advance ct (LampingNeededExpansion.start ct has) hit).term = encode u := by
  let orig := Lambda.Labelled.initLabels (encode t)
  have closed : Lambda.Closed orig.erase := by
    simpa only [orig,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨exposed,next⟩ := next_exposes (LampingNeededExpansion.start ct has) (Lambda.Labelled.init_is_INIT _) closed hit
  obtain ⟨q,first,turn⟩ := LampingFrozenCompleteness.selected step
  have decoded := start_term ct has
  obtain rfl : p = q := Option.some.inj (hit.symm.trans ((congrArg Lambda.loRedex decoded).trans first))
  have source : (LampingNeededExpansion.start ct has).term = orig.erase := decoded.trans (Lambda.Labelled.erase_initLabels _).symm
  have atP : Lambda.BetaAt (LampingNeededExpansion.start ct has).term p (encode u) := by rw [decoded]; exact turn
  obtain ⟨fiber,trace,matching⟩ := initial_fiber (original := orig) (Lambda.Labelled.init_is_INIT _) closed
    source ⟨p,Lambda.loRedex_sound hit⟩ atP exposed
  have atNext : Matches (advance ct (LampingNeededExpansion.start ct has) hit).graph.graph.net (.inl ()) (encode u) := by
    rw [show (advance ct (LampingNeededExpansion.start ct has) hit).graph = _ from next]
    exact matching
  exact ⟨exposed,next,fiber,next.symm ▸ trace,atNext,
    (advance ct (LampingNeededExpansion.start ct has) hit).graph.readback_eq_of_matches _ _ atNext⟩

theorem first_round (ct : t.Closed) (has : Lambda.HasNF (encode t))
    (step : t.nextBeta = some u) (hit : Lambda.loRedex (LampingNeededExpansion.start ct has).term = some p) :
    Matches (advance ct (LampingNeededExpansion.start ct has) hit).graph.graph.net (.inl ()) (encode u) ∧
      (advance ct (LampingNeededExpansion.start ct has) hit).term = encode u := by
  obtain ⟨_,_,_,_,result⟩ := first_round_site ct has step hit
  exact result

/-- All closed head redexes, including erasing and duplicating ones, reach a
    physical checkpoint whose syntax and binders agree with the actual next
    needed graph. Both native frames and the full intervening history remain. -/
theorem head_round {b x : Term} (ct : (FrozenHeadBeta.source b x).Closed)
    (has : Lambda.HasNF (encode (FrozenHeadBeta.source b x))) (o : Oracle) :
    ∃ hit : Lambda.loRedex (LampingNeededExpansion.start ct has).term = some [],
      Trace (RefFire o) [FrozenHeadBeta.rotationEvent b x,FrozenHeadBeta.betaEvent b x]
        (refInit allLAPP (FrozenHeadBeta.source b x)) (FrozenHeadBeta.afterBeta b x) ∧
      Readback.graphInput? (graphOf (FrozenHeadBeta.afterBeta b x).net) = some (b.instantiate x) ∧
      (advance ct (LampingNeededExpansion.start ct has) hit).term = encode (b.instantiate x) ∧
      ∀ v owner, NativeBindingProbe.demandedOwner (FrozenHeadBeta.afterBeta b x).net v = some owner ↔
        ∃ es, LampingBindingCursor.LexicalLoop (advance ct (LampingNeededExpansion.start ct has) hit).graph.graph.net
          (.inl ()) v owner es := by
  have hit : Lambda.loRedex (LampingNeededExpansion.start ct has).term = some [] := by rw [start_term]; rfl
  obtain ⟨matching,same⟩ := first_round ct has (u := b.instantiate x) rfl hit
  exact ⟨hit,(FrozenHeadBeta.trace o ct).1,FrozenHeadSubstitution.graph_input ct,same,
    fun v owner => by rw [NativeBindingProbe.after_beta ct]; exact LampingBindingCursor.binding_iff matching⟩

end S8S10.PortOrigin.NativeStandardSemanticCorrespondence
