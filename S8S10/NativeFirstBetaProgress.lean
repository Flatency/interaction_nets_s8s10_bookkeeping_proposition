import S8S10.NormalInputReadback
import S8S10.FrozenExpansionTransfer

namespace S8S10.PortOrigin.NativeFirstBetaProgress

open Compiler (Builder emit bindTree bindTreeAux)
open Schedule (Trace Terminal)
open AffineAdminPatch (shapePreserving syntaxSlot syntaxTag unary)
open DemandSkeletonRead (Simulation Paired socket)

private abbrev Structural (a : Tag) := a = .dupNeg ∨ a = .eraNeg

/-- The outer edge of a lexical use tree always starts at a binder socket
    or one of the branches of another negative fan. -/
private def Feeder (nodes : List (Nat × Tag)) (e : Endpoint) : Prop :=
  ∃ n k, e = .port n k ∧ (((n,.lam) ∈ nodes ∧ k = 1) ∨
    ((n,.dupNeg) ∈ nodes ∧ (k = 1 ∨ k = 2)))

private theorem Feeder.mono (h : Feeder xs e) (include_ : ∀ {v}, v ∈ xs → v ∈ ys) : Feeder ys e := by
  obtain ⟨n,k,rfl,left | right⟩ := h
  · exact ⟨n,k,rfl,.inl ⟨include_ left.1,left.2⟩⟩
  · exact ⟨n,k,rfl,.inr ⟨include_ right.1,right.2⟩⟩

private structure Inventory (s : Builder) : Prop where
  signs : ∀ {i a}, (i,a) ∈ s.nodes → a ≠ .dupPos ∧ a ≠ .eraPos
  feed : ∀ {i a}, (i,a) ∈ s.nodes → Structural a →
    ∃ e, Feeder s.nodes e ∧ (e,.port i 0) ∈ s.wires

private theorem Inventory.alloc (inv : Inventory s) (tag : Tag) (e : Endpoint) (k : Nat)
    (signs : tag ≠ .dupPos ∧ tag ≠ .eraPos) (new : Structural tag → Feeder s.nodes e ∧ k = 0) :
    Inventory ((s.cell tag).link e (.port s.next k)) := by
  constructor
  · intro i a mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; exact signs
    · exact inv.signs old
  · intro i a mem structure_
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
      obtain ⟨h,rfl⟩ := new structure_
      exact ⟨_,h.mono (List.mem_cons_of_mem _),List.mem_cons_self⟩
    · obtain ⟨src,h,wire⟩ := inv.feed old structure_
      exact ⟨_,h.mono (List.mem_cons_of_mem _),List.mem_cons_of_mem _ wire⟩

private theorem bind_inventory (fuel : Nat) (s : Builder) (src : Endpoint) (xs : List Endpoint)
    (fits : xs.length ≤ fuel) (inv : Inventory s) (root : Feeder s.nodes src) :
    let out := bindTreeAux fuel s src xs fits
    Inventory out ∧ ∀ {row}, row ∈ s.nodes → row ∈ out.nodes := by
  induction fuel,s,src,xs,fits using bindTreeAux.induct with
  | case1 fuel _ _ _ =>
    cases fuel <;> exact ⟨inv.alloc .eraNeg _ 0 (by decide) (fun _ => ⟨root,rfl⟩),List.mem_cons_of_mem _⟩
  | case2 fuel _ _ _ _ =>
    cases fuel <;> exact ⟨⟨inv.signs,fun m h => by
      obtain ⟨p,fd,w⟩ := inv.feed m h
      exact ⟨p,fd,List.mem_cons_of_mem _ w⟩⟩,id⟩
  | case3 _ st _ _ _ _ _ _ _ _ _ _ _ _ left right =>
    have fork := inv.alloc .dupNeg _ 0 (by decide) (fun _ => ⟨root,rfl⟩)
    have branch (k : Nat) (arm : k = 1 ∨ k = 2) :
        Feeder ((st.next,Tag.dupNeg)::st.nodes) (.port st.next k) :=
      ⟨_,_,rfl,.inr ⟨List.mem_cons_self,arm⟩⟩
    obtain ⟨l,kept⟩ := left fork (branch 1 (.inl rfl))
    obtain ⟨r,more⟩ := right l ((branch 2 (.inr rfl)).mono kept)
    exact ⟨r,fun h => more (kept (List.mem_cons_of_mem _ h))⟩

private theorem emit_inventory (t : Term) (A : Placement) (path sink) (s : Builder) (inv : Inventory s) :
    Inventory (emit A path sink s t).1 := by
  induction t generalizing path sink s with
  | var => exact inv
  | lam b ih =>
    let st := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) st b
    have inner := ih (path ++ [.body]) (.port s.next 2) st
      (inv.alloc _ _ _ (by decide) (by rintro (h|h) <;> cases h))
    have resident : (s.next,Tag.lam) ∈ body.1.nodes :=
      (Compiler.CompiledForks.emit_extends A (path ++ [.body]) (.port s.next 2) st b).nodes List.mem_cons_self
    exact (bind_inventory _ body.1 _ (Compiler.binderSinks body.2) (Nat.le_refl _) inner
      ⟨_,_,rfl,.inl ⟨resident,rfl⟩⟩).1
  | app f x ihf ihx =>
    apply ihx
    apply ihf
    apply inv.alloc
    · cases p : A path <;> decide
    · cases p : A path <;> rintro (h|h) <;> cases h

private theorem compiled_inventory (A : Placement) (t : Term) :
    (∀ {n a}, (n,a) ∈ (compileRoot A t).nodes → a ≠ .dupPos ∧ a ≠ .eraPos) ∧
      ∀ {n a}, (n,a) ∈ (compileRoot A t).nodes → Structural a →
        ∃ e, Feeder (compileRoot A t).nodes e ∧ (compileRoot A t).HasWire (.port n 0) e := by
  let s : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have seed : Inventory s := by
    constructor
    · intro i t m; cases List.mem_singleton.mp m; decide
    · intro i t m h; cases List.mem_singleton.mp m; rcases h with eq|eq <;> cases eq
  have inv := emit_inventory t A [] (.port 0 0) s seed
  refine ⟨fun h => inv.signs (List.mem_reverse.mp h),?_⟩
  intro i a h tag
  obtain ⟨e,fd,w⟩ := inv.feed (List.mem_reverse.mp h) tag
  exact ⟨e,fd.mono List.mem_reverse.mpr,.inr (List.mem_reverse.mpr w)⟩

private theorem visible_feeder {g : Net Tag} (reg : FanNativeWires.Regular g) (feed : Feeder g.nodes e) :
    DemandWirePaths.Visible g e := by
  obtain ⟨n,k,rfl,⟨lam,_⟩ | ⟨fan,_⟩⟩ := feed
  · exact DemandWirePaths.visible_port reg lam (by simp [DemandWirePaths.Unary]) k
  · exact DemandWirePaths.visible_port reg fan (by simp [DemandWirePaths.Unary]) k

private theorem not_feeder {g : Net Tag} (reg : FanNativeWires.Regular g) (pos : a = .lam ∨ a = .lapp)
    (live : (i,s) ∈ g.nodes) (same : syntaxTag a = syntaxTag s) :
    ¬ Feeder g.nodes (socket s i (syntaxSlot a 0)) := by
  rintro ⟨j,k,eq,parent⟩
  obtain ⟨rfl,rfl⟩ := Endpoint.port.inj eq
  rcases parent with ⟨lam,slot⟩ | ⟨fan,_⟩
  · obtain rfl := reg.tag_eq live lam
    rcases pos with rfl|rfl <;> cases slot
  · obtain rfl := reg.tag_eq live fan
    rcases pos with rfl|rfl <;> contradiction

private theorem structural_apart (ct : t.Closed) (sim : Simulation g (compileRoot A t) name)
    (live : ActiveAt nativeSignature g i j a b) (pos : a = .lam ∨ a = .lapp) (neg : Structural b) : False := by
  have va : unary a = false := by rcases pos with rfl|rfl <;> rfl
  have vb : unary b = false := by rcases neg with rfl|rfl <;> rfl
  obtain ⟨ap,la,ka⟩ := sim.node live.2.1 va
  obtain ⟨fan,lf,kb⟩ := sim.node live.2.2.1 vb
  have tag : fan = b := by rcases neg with rfl|rfl <;> cases fan <;> first | rfl | contradiction
  subst fan
  let sock := socket ap (name i) (syntaxSlot a 0)
  have positive : DemandSkeletonRead.Paired g (compileRoot A t) name (.port i 0) sock := by
    simpa only [sock,socket,DemandSkeletonRead.syntaxSlot_involutive] using
      (DemandSkeletonRead.Paired.port live.2.1 la va ka (syntaxSlot a 0))
  have negative : DemandSkeletonRead.Paired g (compileRoot A t) name (.port j 0) (.port (name j) 0) := by
    rcases neg with rfl|rfl <;> exact DemandSkeletonRead.Paired.port live.2.2.1 lf rfl rfl 0
  have connected := sim.paths negative positive (.wire live.2.2.2.2.2.symm)
  obtain ⟨src,feed,w⟩ := (compiled_inventory A t).2 lf neg
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A t ct)
  have ordinary : unary ap = false := by rcases pos with rfl|rfl <;> cases ap <;> first | rfl | contradiction
  have vis : DemandWirePaths.Visible (compileRoot A t) sock :=
    (DemandSkeletonPaths.OrdinaryEnd.port la ordinary _).visible reg
  have eq := connected.unique_visible reg (.wire w) vis (visible_feeder reg feed)
  have impossible : ¬ Feeder (compileRoot A t).nodes sock := not_feeder reg pos la ka
  exact impossible (by rwa [eq])

/-- Up to the first beta, every firing preserves all syntax incidences. In
    particular neither operand erasure nor syntax copying can overtake it. -/
theorem next_rule (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (edge : RefFire o r f u) :
    f.action ∈ ConservativeCopyBound.normalActions ∨ f.action = ⟨.lam,.app,none⟩ := by
  have wf := compileRoot_wellFormed A t ct
  have inv := DemandSkeletonInventory.trace pre wf shape (DemandSkeletonInventory.named_initial _)
  have back := DemandSkeletonTransport.simulation (reference_compiled_wellFormed ct pre.steps) wf
    ⟨inv.right,inv.left,fun k t => (inv.occurs k t).symm⟩ (fun col => (DemandSkeletonTransport.cuts_trace pre wf shape col).symm)
  cases edge with
  | @fire i j a b rhs live rule =>
    have forbidden (bad : a = .dupPos ∨ a = .eraPos) : False := by
      have ordinary : unary a = false := by rcases bad with rfl|rfl <;> rfl
      obtain ⟨s,mem,same⟩ := back.node live.2.1 ordinary
      have ok := (compiled_inventory A t).1 mem
      rcases bad with rfl|rfl <;> cases s <;> simp_all [syntaxTag]
    have apart := structural_apart ct back live
    have noFrc : b ≠ .frc := fun h => DemandTransparentTerminal.reachable_no_frc pre.steps j (h ▸ live.2.2.1)
    have classify (a b : Tag) (bit : Bool) : a.principal = .pos → b.principal = .neg →
        ¬ (a = .dupPos ∨ a = .eraPos) → ((a = .lam ∨ a = .lapp) → Structural b → False) → b ≠ .frc →
        actionOf a b bit ∈ ConservativeCopyBound.normalActions ∨ actionOf a b bit = ⟨.lam,.app,none⟩ := by
      cases a <;> cases b <;> cases bit <;> decide +kernel
    exact classify a b _ live.2.2.2.1 live.2.2.2.2.1 forbidden apart noFrc

private theorem shape_append {fs : List Frame} {f : Frame} (left : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (right : shapePreserving f.action.positive f.action.negative = true) :
    ∀ g ∈ fs ++ [f], shapePreserving g.action.positive g.action.negative = true := by
  intro g mem
  rcases List.mem_append.mp mem with before|last
  · exact left _ before
  · exact (List.mem_singleton.mp last).symm ▸ right

private theorem prefix_aux {r s : RefState} {ps fs : List Frame} (ct : t.Closed)
    (prefixRun : Trace (RefFire o) ps (refInit A t) r)
    (prefixShape : ∀ f ∈ ps, shapePreserving f.action.positive f.action.negative = true)
    (suffixRun : Trace (RefFire o) fs r s) (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) :
    ∀ f ∈ fs, f.action ∈ ConservativeCopyBound.normalActions := by
  induction suffixRun generalizing ps with
  | nil => simp
  | cons edge _ ih =>
    have first := (next_rule ct prefixRun prefixShape edge).resolve_right (noBeta _ List.mem_cons_self)
    have tail := ih (prefixRun.append (.cons edge .nil)) (shape_append prefixShape (NormalInputReadback.preserves _ first))
      (fun f mem => noBeta f (List.mem_cons_of_mem _ mem))
    intro f mem
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ first) (tail f)

/-- Every prefix with no native beta yet has exact readback and a linear
    length bound. These statements also cover sources without a normal form. -/
theorem before_beta (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) :
    (∀ f ∈ fs, f.action ∈ ConservativeCopyBound.normalActions) ∧
      fs.length ≤ 6 * (compileRoot A t).nodes.length ∧
      ∀ v, DemandTransparentRead.ReadsRoot r.net v ↔ t = v := by
  have actions := prefix_aux ct .nil (by simp) pre noBeta
  have sh := fun f hf => NormalInputReadback.preserves _ (actions f hf)
  have zero : AffinePotential.copies (fs.map Frame.action) = 0 := by
    apply List.countP_eq_zero.mpr
    intro a mem
    obtain ⟨f,atF,rfl⟩ := List.mem_map.mp mem
    simp [(ConservativeCopyBound.normal_action_restrictions (actions f atF)).2.2.2.2.2.2.2]
  refine ⟨actions,by simpa [zero] using AffinePotential.compiled_prefix ct pre,fun v => ?_⟩
  exact (DemandSkeletonTransport.read_iff pre (compileRoot_wellFormed _ _ ct) sh).symm.trans
    (DemandTransparentRead.compile_iff A ct v)

/-- Any prefix before the first beta can be continued to a literal LAM × APP
    interaction. All preceding firings preserve the input, even under binders
    and inside neutral spines. The bound counts all preparatory firings. -/
theorem first_beta (ct : t.Closed) (redex : t.nextBeta = some v)
    (pre : Trace (RefFire o) fs (refInit A t) r) (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) :
    ∃ gs s f z, Trace (RefFire o) gs r s ∧ RefFire o s f z ∧ f.action = ⟨.lam,.app,none⟩ ∧
      (∀ g ∈ gs, g.action ∈ ConservativeCopyBound.normalActions) ∧
      fs.length + gs.length ≤ 6 * (compileRoot A t).nodes.length ∧ DemandTransparentRead.ReadsRoot s.net t := by
  obtain ⟨_,bound,read⟩ := before_beta ct pre noBeta
  have here := (read t).mpr rfl
  cases found : ReferenceDriver.next o r with
  | none =>
    have halt := ReferenceDriver.next_none.mp found
    have term := (DemandTransparentTerminal.terminal_iff ct pre.steps halt).mp here
    have nf := DemandPhase.terminal_normal ct pre.steps halt term
    exact ((Term.normal_iff_no_beta _).mp nf v (Term.nextBeta_sound redex)).elim
  | some s =>
    obtain ⟨f,edge⟩ := ReferenceDriver.next_step found
    by_cases beta : f.action = ⟨.lam,.app,none⟩
    · exact ⟨[],r,f,s,.nil,edge,beta,by simp,by simpa using bound,here⟩
    · have joined := pre.append (.cons edge .nil)
      have free : ∀ g ∈ fs ++ [f], g.action ≠ ⟨.lam,.app,none⟩ := by
        intro g mem
        rcases List.mem_append.mp mem with old|last
        · exact noBeta _ old
        · exact (List.mem_singleton.mp last).symm ▸ beta
      have nextBound := (before_beta ct joined free).2.1
      have shape := (next_rule ct pre (fun f mem => NormalInputReadback.preserves _ ((before_beta ct pre noBeta).1 f mem)) edge).resolve_right beta
      obtain ⟨gs,u,g,z,later,hit,act,sh,cost,reads⟩ := first_beta ct redex joined free
      exact ⟨f::gs,u,g,z,.cons edge later,hit,act,by simpa using And.intro shape sh,
        by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cost,reads⟩
termination_by 6 * (compileRoot A t).nodes.length - fs.length
decreasing_by simp only [List.length_append,List.length_singleton] at *; omega

/-- The complete physical prefix through its first beta is accepted by any
    partial source reader, with exactly the same frames and history. -/
theorem first_beta_reported (R : SourceTableSemantics.Reader) (ct : t.Closed) (redex : t.nextBeta = some v)
    (pre : Trace (RefFire o) fs (refInit A t) r) (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) :
    ∃ gs s f z, Trace (RefFire o) gs r s ∧ RefFire o s f z ∧ f.action = ⟨.lam,.app,none⟩ ∧
      Trace (SourceTableSemantics.Fires R t) (fs ++ gs ++ [f]) (refInit A t) z ∧
      fs.length + gs.length ≤ 6 * (compileRoot A t).nodes.length ∧ DemandTransparentRead.ReadsRoot s.net t := by
  obtain ⟨gs,s,f,z,run,fire,hit,actions,cost,read⟩ := first_beta ct redex pre noBeta
  refine ⟨gs,s,f,z,run,fire,hit,FrozenExpansionTransfer.report_trace ((pre.append run).append (.cons fire .nil)) ?_,cost,read⟩
  intro g mem
  rcases List.mem_append.mp mem with front|last
  · rcases List.mem_append.mp front with before|later
    · exact (ConservativeCopyBound.normal_action_restrictions ((before_beta ct pre noBeta).1 g before)).2.1
    · exact (ConservativeCopyBound.normal_action_restrictions (actions g later)).2.1
  · obtain rfl := List.mem_singleton.mp last
    rw [hit]

/-- Pull a test on surviving syntax sockets back across beta. Logical slot 1
    tests both the argument and its binder, and slot 2 the body and result. -/
def spliceColors (lam app : Nat) (argument result : Bool) (visible : Endpoint → Bool) : Endpoint → Bool
  | .pin k => visible (.pin k)
  | .port n k =>
    if n = lam ∨ n = app then
      match k with | 0 => false | 1 => argument | _ => result
    else visible (.port n k)

private theorem patch_colors (sockets : Nat → Bool) (color : Endpoint → Bool) (base : Nat) :
    ContractColorExtension.Mono (ContractColorExtension.rhsColor base color sockets) IdentityBetaContext.patch.wires ↔
      sockets 0 = sockets 2 ∧ sockets 1 = sockets 3 := by
  constructor
  · intro ok
    exact ⟨ok _ _ List.mem_cons_self,ok _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro ⟨argument,result⟩ x y w
    simp only [IdentityBetaContext.patch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at w
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact argument
    · exact result

private theorem beta_cuts (wf : g.WellFormed nativeSignature boundary) (cut : ActiveAt nativeSignature g i j .lam .app)
    (named : DemandSkeletonInventory.Named g name) (visible : Endpoint → Bool) :
    DemandSkeletonCuts.Admits (IdentityBetaContext.after g i j) name visible ↔
      ∃ argument result, DemandSkeletonCuts.Admits g name (spliceColors (name i) (name j) argument result visible) := by
  let after := IdentityBetaContext.after g i j
  have typed := nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)
  have wf' := contract_wellFormed wf cut typed
  have compare (hidden sockets : Nat → Bool) (eq : sockets 0 = sockets 2 ∧ sockets 1 = sockets 3) :
      ContractColorExtension.Mono (ContractColorExtension.oldColor i j 2 (DemandSkeletonCuts.paint after name visible hidden) sockets false) g.wires ↔
        ContractColorExtension.Mono (DemandSkeletonCuts.paint g name
          (spliceColors (name i) (name j) (sockets 0) (sockets 1) visible) hidden) g.wires := by
    have endpoint {e v} (wire : g.HasWire e v) :
        ContractColorExtension.oldColor i j 2 (DemandSkeletonCuts.paint after name visible hidden) sockets false e =
          DemandSkeletonCuts.paint g name (spliceColors (name i) (name j) (sockets 0) (sockets 1) visible) hidden e := by
      cases e with
      | pin => rfl
      | port n k =>
        let reg := FanNativeWires.Regular.of_wellFormed wf
        by_cases lam : n = i
        · subst n
          have bound := FanNativeWires.slot_of_wire reg cut.2.1 wire
          change k ≤ 2 at bound
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;>
            simp [ContractColorExtension.oldColor,ContractWire.oldEnd,ContractColorExtension.lift,DemandSkeletonCuts.paint,
              DemandSkeletonCuts.tag_live wf cut.2.1,spliceColors,syntaxSlot,unary]
        by_cases app : n = j
        · subst n
          have bound := FanNativeWires.slot_of_wire reg cut.2.2.1 wire
          change k ≤ 2 at bound
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;>
            simp [ContractColorExtension.oldColor,ContractWire.oldEnd,ContractColorExtension.lift,DemandSkeletonCuts.paint,
              DemandSkeletonCuts.tag_live wf cut.2.2.1,spliceColors,syntaxSlot,unary,lam,eq.1,eq.2]
        obtain ⟨tag,old,_⟩ := reg.declared (FanNativeWires.end_of_wire wire)
        have kept : (n,tag) ∈ after.nodes := contract_retains_node old lam app
        have current : DemandSkeletonCuts.tagAt after n = tag := DemandSkeletonCuts.tag_live wf' kept
        have prior := DemandSkeletonCuts.tag_live wf old
        cases hiddenTag : unary tag with
        | true =>
          simp [ContractColorExtension.oldColor,ContractWire.oldEnd,ContractColorExtension.lift,DemandSkeletonCuts.paint,
            lam,app,current,prior,hiddenTag]
        | false =>
          have here : DemandSkeletonInventory.Visible g n (syntaxTag tag) := ⟨tag,old,hiddenTag,rfl⟩
          have distinct : ¬ (name n = name i ∨ name n = name j) := by
            rintro (a|a)
            · exact lam (named here (t := .lam) ⟨.lam,cut.2.1,rfl,rfl⟩ a)
            · exact app (named here (t := .app) ⟨.app,cut.2.2.1,rfl,rfl⟩ a)
          simp [ContractColorExtension.oldColor,ContractWire.oldEnd,ContractColorExtension.lift,DemandSkeletonCuts.paint,
            lam,app,current,prior,hiddenTag,spliceColors,distinct]
    apply forall_congr'; intro x; apply forall_congr'; intro y; apply forall_congr'; intro member
    rw [endpoint (Or.inl member),endpoint (Or.inr member)]
  constructor
  · rintro ⟨hidden,ok⟩
    obtain ⟨sockets,old,patch⟩ := (ContractColorExtension.contract_iff wf cut typed _ false).mp ok
    exact ⟨sockets 0,sockets 1,hidden,(compare hidden sockets ((patch_colors ..).mp patch)).mp old⟩
  · rintro ⟨argument,result,hidden,old⟩
    let sockets (k : Nat) := if k = 0 ∨ k = 2 then argument else result
    have same : sockets 0 = sockets 2 ∧ sockets 1 = sockets 3 := by simp [sockets]
    refine ⟨hidden,(ContractColorExtension.contract_iff wf cut typed _ false).mpr
      ⟨sockets,(compare hidden sockets same).mpr ?_,(patch_colors ..).mpr same⟩⟩
    simpa [sockets] using old

/-- Exact wiring of the first beta residual at all named ordinary sockets,
    after suppressing unary demand cells. This includes the outside context,
    every original lexical fan, and components disconnected from the root. -/
theorem first_beta_splice (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) (visible : Endpoint → Bool) :
    DemandSkeletonCuts.Admits u.net (DemandSkeletonCuts.names r.past) visible ↔
      ∃ argument result, DemandSkeletonCuts.Admits (compileRoot A t) id
        (spliceColors (DemandSkeletonCuts.names r.past f.positiveId) (DemandSkeletonCuts.names r.past f.negativeId)
          argument result visible) := by
  have wf := compileRoot_wellFormed A t ct
  have shape := fun f mem => NormalInputReadback.preserves _ ((before_beta ct pre noBeta).1 f mem)
  have inv := DemandSkeletonInventory.trace pre wf shape (DemandSkeletonInventory.named_initial _)
  cases edge with
  | @fire i j a k rhs cut rule =>
    obtain rfl : a = .lam := congrArg Action.positive beta
    obtain rfl : k = .app := congrArg Action.negative beta
    obtain rfl := Option.some.inj (rule.symm.trans (IdentityBetaContext.native_patch _))
    apply (beta_cuts (reference_compiled_wellFormed ct pre.steps) cut inv.right visible).trans
    apply exists_congr; intro arg; apply exists_congr; intro result
    exact (DemandSkeletonTransport.cuts_trace pre wf shape _).symm

/-- Decide whether two surviving ordinary sockets are joined through unary
    demand cells using only the original compilation and the two beta seams. -/
theorem first_beta_paths (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) (hx : DemandSkeletonPaths.OrdinaryEnd u.net x)
    (hy : DemandSkeletonPaths.OrdinaryEnd u.net y) (distinct : x ≠ y) :
    DemandWirePaths.Path u.net x y ↔ ∀ visible argument result, DemandSkeletonCuts.Admits (compileRoot A t) id
      (spliceColors (DemandSkeletonCuts.names r.past f.positiveId) (DemandSkeletonCuts.names r.past f.negativeId)
        argument result visible) →
      visible (DemandSkeletonPaths.socketOf u.net (DemandSkeletonCuts.names r.past) x) =
        visible (DemandSkeletonPaths.socketOf u.net (DemandSkeletonCuts.names r.past) y) := by
  have wf := compileRoot_wellFormed A t ct
  have shape := fun f mem => NormalInputReadback.preserves _ ((before_beta ct pre noBeta).1 f mem)
  have inv := DemandSkeletonInventory.trace pre wf shape (DemandSkeletonInventory.named_initial _)
  have retained (n : Nat) (tag : Tag) (live : (n,tag) ∈ u.net.nodes) : (n,tag) ∈ r.net.nodes := by
    cases edge with
    | @fire i j a k rhs cut rule =>
      obtain rfl : a = .lam := congrArg Action.positive beta
      obtain rfl : k = .app := congrArg Action.negative beta
      obtain rfl := Option.some.inj (rule.symm.trans (IdentityBetaContext.native_patch _))
      simp only [contract,IdentityBetaContext.patch,List.map_nil,List.append_nil] at live
      exact (List.mem_filter.mp live).1
  have injective : DemandSkeletonPaths.NamesInjective u.net (DemandSkeletonCuts.names r.past) :=
    fun a b oa ob same => inv.right ⟨_,retained _ _ a,oa,rfl⟩ ⟨_,retained _ _ b,ob,rfl⟩ same
  rw [DemandSkeletonPaths.path_iff_admits (edge.wellFormed (reference_compiled_wellFormed ct pre.steps)) injective hx hy distinct]
  constructor
  · exact fun path vis a b source => path vis ((first_beta_splice ct pre noBeta edge beta vis).mpr ⟨a,b,source⟩)
  · intro path vis current
    obtain ⟨a,b,source⟩ := (first_beta_splice ct pre noBeta edge beta vis).mp current
    exact path vis a b source

private structure Survivor (source result : Net Tag) (name : Nat → Nat) (lam app n : Nat) (tag : Tag) where
  id : Nat
  kind : Tag
  old : (n,tag) ∈ source.nodes
  live : (id,kind) ∈ result.nodes
  renamed : name id = n
  ordinary : unary tag = false
  stillOrdinary : unary kind = false
  kindEq : syntaxTag kind = syntaxTag tag
  away : n ≠ lam ∧ n ≠ app

private abbrev Survives (A : Placement) (t : Term) (r u : RefState) (f : Frame) (n : Nat) (tag : Tag) :=
  Survivor (compileRoot A t) u.net (DemandSkeletonCuts.names r.past)
    (DemandSkeletonCuts.names r.past f.positiveId) (DemandSkeletonCuts.names r.past f.negativeId) n tag

private theorem survivor (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) (old : (n,tag) ∈ (compileRoot A t).nodes) (ordinary : unary tag = false)
    (notLam : syntaxTag tag = .lam → n ≠ DemandSkeletonCuts.names r.past f.positiveId)
    (notApp : syntaxTag tag = .app → n ≠ DemandSkeletonCuts.names r.past f.negativeId) :
    Nonempty (Survives A t r u f n tag) := by
  have wf := compileRoot_wellFormed A t ct
  have shape := fun f mem => NormalInputReadback.preserves _ ((before_beta ct pre noBeta).1 f mem)
  have inv := DemandSkeletonInventory.trace pre wf shape (DemandSkeletonInventory.named_initial _)
  obtain ⟨m,⟨s,resident,keep,kind⟩,chosen,_⟩ := inv.forward (t := syntaxTag tag) ⟨tag,old,ordinary,rfl⟩
  have eq : DemandSkeletonCuts.names r.past m = n := chosen
  have reg := FanNativeWires.Regular.of_wellFormed (reference_compiled_wellFormed ct pre.steps)
  cases edge with
  | @fire i j a b rhs cut rule =>
    obtain rfl : a = .lam := congrArg Action.positive beta
    obtain rfl : b = .app := congrArg Action.negative beta
    have ni : m ≠ i := by
      rintro rfl
      cases reg.tag_eq resident cut.2.1
      exact notLam kind.symm eq.symm
    have nj : m ≠ j := by
      rintro rfl
      cases reg.tag_eq resident cut.2.2.1
      exact notApp kind.symm eq.symm
    have seen : DemandSkeletonInventory.Visible r.net m (syntaxTag tag) := ⟨s,resident,keep,kind⟩
    exact ⟨⟨m,s,old,contract_retains_node resident ni nj,eq,ordinary,keep,kind,
      fun e => ni (inv.right seen (t := .lam) ⟨.lam,cut.2.1,rfl,rfl⟩ (eq.trans e)),
      fun e => nj (inv.right seen (t := .app) ⟨.app,cut.2.2.1,rfl,rfl⟩ (eq.trans e))⟩⟩

private theorem named_socket (wf : g.WellFormed nativeSignature boundary) (live : (n,tag) ∈ g.nodes) (name k) :
    DemandSkeletonPaths.socketOf g name (socket tag n k) = .port (name n) k := by
  simp only [DemandSkeletonPaths.socketOf,socket,DemandSkeletonCuts.tag_live wf live,DemandSkeletonRead.syntaxSlot_involutive]

private theorem surviving_link (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩)
    (l : Survives A t r u f n s) (h : Survives A t r u f m v)
    (separate : socket s n k ≠ socket v m j)
    (forced : ∀ vis a b, DemandSkeletonCuts.Admits (compileRoot A t) id
      (spliceColors (DemandSkeletonCuts.names r.past f.positiveId) (DemandSkeletonCuts.names r.past f.negativeId) a b vis) →
      vis (.port n k) = vis (.port m j)) :
    DemandWirePaths.Path u.net (socket l.kind l.id k) (socket h.kind h.id j) := by
  have wf := compileRoot_wellFormed A t ct
  have wu := edge.wellFormed (reference_compiled_wellFormed ct pre.steps)
  let name := DemandSkeletonCuts.names r.past
  have nt := named_socket wu l.live name k
  have mt := named_socket wu h.live name j
  rw [show name l.id = n from l.renamed] at nt
  rw [show name h.id = m from h.renamed] at mt
  have n0 := named_socket wf l.old id k
  have m0 := named_socket wf h.old id j
  have oldL := DemandSkeletonPaths.OrdinaryEnd.port l.old l.ordinary (syntaxSlot s k)
  have oldR := DemandSkeletonPaths.OrdinaryEnd.port h.old h.ordinary (syntaxSlot v j)
  have inj : DemandSkeletonPaths.NamesInjective (compileRoot A t) id := fun _ _ _ _ eq => eq
  have ne : socket l.kind l.id k ≠ socket h.kind h.id j := by
    intro eq
    apply separate
    apply DemandSkeletonPaths.socketOf_injective inj oldL oldR
    exact n0.trans (nt.symm.trans ((congrArg (DemandSkeletonPaths.socketOf u.net name) eq).trans (mt.trans m0.symm)))
  apply (first_beta_paths ct pre noBeta edge beta (.port l.live l.stillOrdinary _) (.port h.live h.stillOrdinary _) ne).mpr
  intro visible arg result admissible
  change visible (DemandSkeletonPaths.socketOf u.net name (socket l.kind l.id k)) =
    visible (DemandSkeletonPaths.socketOf u.net name (socket h.kind h.id j))
  rw [nt,mt]
  exact forced visible arg result admissible

private theorem color_socket (wf : g.WellFormed nativeSignature boundary) (live : (n,tag) ∈ g.nodes)
    (ordinary : unary tag = false) (visible hidden k) :
    DemandSkeletonCuts.paint g id visible hidden (socket tag n k) = visible (.port n k) := by
  simp only [socket,DemandSkeletonCuts.paint,DemandSkeletonCuts.tag_live wf live,ordinary,Bool.false_eq_true,
    if_false,id_eq,DemandSkeletonRead.syntaxSlot_involutive]

private theorem surviving_wire (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩)
    (l : Survives A t r u f n s) (h : Survives A t r u f m v)
    (wire : (compileRoot A t).HasWire (socket s n k) (socket v m j)) :
    DemandWirePaths.Path u.net (socket l.kind l.id k) (socket h.kind h.id j) := by
  have wf := compileRoot_wellFormed A t ct
  apply surviving_link ct pre noBeta edge beta l h ((DemandWirePaths.Path.wire wire).distinct (.of_wellFormed wf))
  rintro vis a b ⟨hidden,mono⟩
  have eq := WireObservation.Monochrome.across mono wire
  rw [color_socket wf l.old l.ordinary,color_socket wf h.old h.ordinary] at eq
  simpa only [spliceColors,if_neg (not_or.mpr l.away),if_neg (not_or.mpr h.away)] using eq

private theorem beta_parents (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩) :
    (DemandSkeletonCuts.names r.past f.positiveId,Tag.lam) ∈ (compileRoot A t).nodes ∧
      ∃ kind, (DemandSkeletonCuts.names r.past f.negativeId,kind) ∈ (compileRoot A t).nodes ∧
        (kind = .app ∨ kind = .lapp) := by
  have shape := fun f mem => NormalInputReadback.preserves _ ((before_beta ct pre noBeta).1 f mem)
  have inv := DemandSkeletonInventory.trace pre (compileRoot_wellFormed A t ct) shape (DemandSkeletonInventory.named_initial _)
  cases edge with
  | @fire i j a b rhs cut rule =>
    obtain rfl : a = .lam := congrArg Action.positive beta
    obtain rfl : b = .app := congrArg Action.negative beta
    obtain ⟨x,⟨l,lam,_,kl⟩,ex,_⟩ := inv.backward (t := .lam) ⟨.lam,cut.2.1,rfl,rfl⟩
    obtain ⟨y,⟨k,app,_,ka⟩,ey,_⟩ := inv.backward (t := .app) ⟨.app,cut.2.2.1,rfl,rfl⟩
    obtain rfl : l = .lam := by cases l <;> first | rfl | contradiction
    have rx : x = DemandSkeletonCuts.names r.past i := ex
    have ry : y = DemandSkeletonCuts.names r.past j := ey
    exact ⟨rx ▸ lam,k,ry ▸ app,by cases k <;> first | exact .inl rfl | exact .inr rfl | contradiction⟩

private theorem through_argument (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩)
    (l : Survives A t r u f n s) (h : Survives A t r u f m v)
    (enter : (compileRoot A t).HasWire (socket s n k) (.port (DemandSkeletonCuts.names r.past f.positiveId) 1))
    (leave : (compileRoot A t).HasWire (.port (DemandSkeletonCuts.names r.past f.negativeId) 1) (socket v m j)) :
    DemandWirePaths.Path u.net (socket l.kind l.id k) (socket h.kind h.id j) := by
  have wf := compileRoot_wellFormed A t ct
  have reg := FanNativeWires.Regular.of_wellFormed wf
  obtain ⟨lam,kind,app,kindEq⟩ := beta_parents ct pre noBeta edge beta
  apply surviving_link ct pre noBeta edge beta l h
  · rintro eq
    rw [eq] at enter
    have same := (Endpoint.port.inj (unique_mate reg.unique enter leave.symm)).1
    rw [same] at lam
    have tag := reg.tag_eq lam app
    rcases kindEq with rfl|rfl <;> cases tag
  · rintro vis a b ⟨hidden,mono⟩
    have a1 := WireObservation.Monochrome.across mono enter
    have b1 := WireObservation.Monochrome.across mono leave
    rw [color_socket wf l.old l.ordinary] at a1
    rw [color_socket wf h.old h.ordinary] at b1
    let col := spliceColors (DemandSkeletonCuts.names r.past f.positiveId) (DemandSkeletonCuts.names r.past f.negativeId) a b vis
    have lamColor := color_socket wf lam rfl col hidden 1
    rcases kindEq with rfl|rfl <;> (
      have appColor := color_socket wf app rfl col hidden 1
      rw [show (.port (DemandSkeletonCuts.names r.past f.positiveId) 1) = socket .lam _ 1 from rfl,lamColor] at a1
      first | rw [show (.port (DemandSkeletonCuts.names r.past f.negativeId) 1) = socket .app _ 1 from rfl,appColor] at b1
            | rw [show (.port (DemandSkeletonCuts.names r.past f.negativeId) 1) = socket .lapp _ 1 from rfl,appColor] at b1
      simp only [col,spliceColors,if_neg (not_or.mpr l.away),if_neg (not_or.mpr h.away),true_or,or_true,if_true] at a1 b1
      exact a1.trans b1)

private theorem fan_read (reg : FanNativeWires.Regular g) (live : (q,Tag.dupNeg) ∈ g.nodes) (branch : k = 1 ∨ k = 2)
    (walk : DemandWirePaths.Path g e (.port q k)) (tail : DemandTransparentRead.ReadsAt g env (.port q 0) value) :
    DemandTransparentRead.ReadsAt g env e value := by
  obtain ⟨last,w,transfer⟩ := walk.last_wire reg
  have view : DemandTransparentRead.view g last = .follow (.port q 0) := by
    rcases branch with rfl|rfl <;>
      (simp only [DemandTransparentRead.view,Readback.view,ReadbackSockets.mate_of_wire reg w,ReadbackSockets.label_of_mem reg live] <;> rfl)
  obtain ⟨d,ok⟩ := tail
  exact (transfer _ _).mpr ⟨d+1,by simpa only [DemandTransparentRead.readAt,view] using ok⟩

private theorem owner_read (reg : FanNativeWires.Regular g) (live : (q,Tag.lam) ∈ g.nodes)
    (walk : DemandWirePaths.Path g e (.port q 1)) (i : Fin env.length) (index : env.finIdxOf? q = some i) :
    DemandTransparentRead.ReadsAt g env e (.var i.val) := by
  obtain ⟨last,w,transfer⟩ := walk.last_wire reg
  have view : DemandTransparentRead.view g last = .binder q := by
    simp only [DemandTransparentRead.view,Readback.view,ReadbackSockets.mate_of_wire reg w,ReadbackSockets.label_of_mem reg live]
    rfl
  exact (transfer _ _).mpr ⟨1,by simp [DemandTransparentRead.readAt,view,index]⟩

private theorem follow_binder (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩)
    (chain : Compiler.BinderReadPath (compileRoot A t) e end_) (cursor : Survives A t r u f n tag)
    (start : e = socket tag n k) (direct : ∀ {addr kind slot} (s : Survives A t r u f addr kind),
      (compileRoot A t).HasWire (socket kind addr slot) end_ → DemandTransparentRead.ReadsAt u.net env (socket s.kind s.id slot) value) :
    DemandTransparentRead.ReadsAt u.net env (socket cursor.kind cursor.id k) value := by
  have reg := FanNativeWires.Regular.of_wellFormed (edge.wellFormed (reference_compiled_wellFormed ct pre.steps))
  induction chain generalizing n tag k with
  | direct wire => exact direct cursor (start ▸ wire)
  | @via _ _ fan arm wire branch fork _ ih =>
    obtain ⟨q⟩ := survivor ct pre noBeta edge beta fork rfl (by intro h; cases h) (by intro h; cases h)
    have kind : q.kind = .dupNeg := by
      have same := q.kindEq
      cases eq : q.kind <;> simp_all [syntaxTag]
    have resident : (q.id,Tag.dupNeg) ∈ u.net.nodes := by simpa only [kind] using q.live
    have walk := surviving_wire ct pre noBeta edge beta cursor q (j := arm) (start ▸ wire)
    have tail := ih (k := 0) q rfl direct
    rw [kind] at walk tail
    exact fan_read reg resident branch walk tail

/-- Every surviving original variable socket still reads its lexical binder in
    the actual first-beta residual, through the entire physical negative fan
    tree and any number of demand cells. The enclosing term may be open at
    this socket, and the statement applies to every caller's binder stack. -/
theorem retained_binding (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩)
    (old : (n,tag) ∈ (compileRoot A t).nodes) (ordinary : unary tag = false)
    (apart : n ≠ DemandSkeletonCuts.names r.past f.positiveId ∧ n ≠ DemandSkeletonCuts.names r.past f.negativeId)
    (binder : (owner,.lam) ∈ (compileRoot A t).nodes) (kept : owner ≠ DemandSkeletonCuts.names r.past f.positiveId)
    (route : Compiler.BinderReadPath (compileRoot A t) (socket tag n k) (.port owner 1)) :
    ∃ sink tag' owner', (sink,tag') ∈ u.net.nodes ∧ (owner',.lam) ∈ u.net.nodes ∧
      DemandSkeletonCuts.names r.past sink = n ∧ DemandSkeletonCuts.names r.past owner' = owner ∧
      syntaxTag tag' = syntaxTag tag ∧ ∀ (env : List Nat) (i : Fin env.length), env.finIdxOf? owner' = some i →
        DemandTransparentRead.ReadsAt u.net env (socket tag' sink k) (.var i.val) := by
  obtain ⟨source⟩ := survivor ct pre noBeta edge beta old ordinary (fun _ => apart.1) (fun _ => apart.2)
  obtain ⟨parent⟩ := survivor ct pre noBeta edge beta binder rfl (fun _ => kept) (by intro h; cases h)
  have base : parent.kind = .lam := by
    have same := parent.kindEq
    cases eq : parent.kind <;> simp_all [syntaxTag]
  have target : (parent.id,Tag.lam) ∈ u.net.nodes := by simpa only [base] using parent.live
  have reg := FanNativeWires.Regular.of_wellFormed (edge.wellFormed (reference_compiled_wellFormed ct pre.steps))
  refine ⟨source.id,source.kind,parent.id,source.live,target,source.renamed,parent.renamed,source.kindEq,?_⟩
  intro env i index
  apply follow_binder ct pre noBeta edge beta route source rfl
  intro addr kind slot s wire
  have walk := surviving_wire ct pre noBeta edge beta s parent (j := 1) wire
  rw [base] at walk
  exact owner_read reg target walk i index

/-- When an open variable is substituted, each surviving use of the removed
    binder reads the operand's own outer lambda in the actual residual. Both
    use trees may contain arbitrary numbers of negative fans. -/
theorem substituted_binding (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (noBeta : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (edge : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩)
    (old : (n,tag) ∈ (compileRoot A t).nodes) (ordinary : unary tag = false)
    (apart : n ≠ DemandSkeletonCuts.names r.past f.positiveId ∧ n ≠ DemandSkeletonCuts.names r.past f.negativeId)
    (binder : (owner,.lam) ∈ (compileRoot A t).nodes) (kept : owner ≠ DemandSkeletonCuts.names r.past f.positiveId)
    (use : Compiler.BinderReadPath (compileRoot A t) (socket tag n k) (.port (DemandSkeletonCuts.names r.past f.positiveId) 1))
    (argument : Compiler.BinderReadPath (compileRoot A t) (.port (DemandSkeletonCuts.names r.past f.negativeId) 1) (.port owner 1)) :
    ∃ sink tag' owner', (sink,tag') ∈ u.net.nodes ∧ (owner',.lam) ∈ u.net.nodes ∧
      DemandSkeletonCuts.names r.past sink = n ∧ DemandSkeletonCuts.names r.past owner' = owner ∧
      syntaxTag tag' = syntaxTag tag ∧ ∀ (env : List Nat) (i : Fin env.length), env.finIdxOf? owner' = some i →
        DemandTransparentRead.ReadsAt u.net env (socket tag' sink k) (.var i.val) := by
  obtain ⟨source⟩ := survivor ct pre noBeta edge beta old ordinary (fun _ => apart.1) (fun _ => apart.2)
  obtain ⟨parent⟩ := survivor ct pre noBeta edge beta binder rfl (fun _ => kept) (by intro h; cases h)
  have base : parent.kind = .lam := by
    have same := parent.kindEq
    cases eq : parent.kind <;> simp_all [syntaxTag]
  have target : (parent.id,Tag.lam) ∈ u.net.nodes := by simpa only [base] using parent.live
  have reg := FanNativeWires.Regular.of_wellFormed (edge.wellFormed (reference_compiled_wellFormed ct pre.steps))
  refine ⟨source.id,source.kind,parent.id,source.live,target,source.renamed,parent.renamed,source.kindEq,?_⟩
  intro env i index
  apply follow_binder ct pre noBeta edge beta use source rfl
  intro addr kind slot s enter
  cases argument with
  | direct leave =>
    have walk := through_argument ct pre noBeta edge beta s parent (j := 1) enter leave
    rw [base] at walk
    exact owner_read reg target walk i index
  | @via _ _ _ arm leave branch fork rest =>
    obtain ⟨q⟩ := survivor ct pre noBeta edge beta fork rfl (by intro h; cases h) (by intro h; cases h)
    have fan : q.kind = .dupNeg := by
      have same := q.kindEq
      cases eq : q.kind <;> simp_all [syntaxTag]
    have resident : (q.id,Tag.dupNeg) ∈ u.net.nodes := by simpa only [fan] using q.live
    have walk := through_argument ct pre noBeta edge beta s q (j := arm) enter leave
    rw [fan] at walk
    apply fan_read reg resident branch walk
    change DemandTransparentRead.ReadsAt u.net env (socket .dupNeg q.id 0) (.var i.val)
    have tail : DemandTransparentRead.ReadsAt u.net env (socket q.kind q.id 0) (.var i.val) := by
      apply follow_binder ct pre noBeta edge beta rest q rfl
      intro a tag' k' h final
      have bound := surviving_wire ct pre noBeta edge beta h parent (j := 1) final
      rw [base] at bound
      exact owner_read reg target bound i index
    simpa only [fan] using tail

end S8S10.PortOrigin.NativeFirstBetaProgress
