import S8S10.NativeFanRelabelling
import S8S10.LampingReadbackConstruction
import S8S10.ClassicalReadbackTransport

namespace S8S10.PortOrigin.NativeTerminalSemanticCorrespondence

open Lamping Lamping.AG Lamping.AG.Readback Lamping.AG.Readback.OccurrenceData
open NativeFanRelabelling

variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
  [Lamping.Graph.FiniteNames W] {g : Lamping.Graph.Net AG.signature N B W} {root : B}

section Execution
variable [DecidableEq N] [DecidableEq B] [DecidableEq W]

private def Selected : Tree g → Prop
  | .var c k => binderCandidates g c.frames c.arrival.1 c.path c.output = [k]
  | .lam _ body => Selected body
  | .app _ fn arg => Selected fn ∧ Selected arg

private theorem selected_next {before after : State g} (actual : step g before = .next after)
    (old : ∀ t ∈ before.values, Selected t) : ∀ t ∈ after.values, Selected t := by
  rcases before with ⟨tasks,values⟩
  cases tasks with
  | nil => cases values with
    | nil => cases actual
    | cons t vs => cases vs <;> cases actual
  | cons task rest =>
    cases task with
    | buildLam cur =>
      cases values with
      | nil => cases actual
      | cons t vs =>
        cases actual
        simpa only [Selected,List.forall_mem_cons] using old
    | buildApp cur =>
      cases values with
      | nil => cases actual
      | cons a vs => cases vs with
        | nil => cases actual
        | cons f vs =>
          cases actual
          simp only [Selected,List.forall_mem_cons] at old ⊢
          exact ⟨⟨old.2.1,old.1⟩,old.2.2⟩
    | read departure input stem frames =>
      simp only [step] at actual
      split at actual
      · cases actual
      · cases actual; exact old
      · split at actual <;> split at actual <;> cases actual <;> try exact old
        rename_i selected
        simp only [List.forall_mem_cons,Selected,Cursor.path]
        exact ⟨selected,old⟩

private theorem selected_at {tree sub : Tree g} {p : Lambda.Path} (ok : Selected tree)
    (atP : tree.nodeAt p = some sub) : Selected sub := by
  induction p generalizing tree with
  | nil => cases tree <;> cases atP <;> exact ok
  | cons d p ih =>
    cases tree with
    | var => cases d <;> cases atP
    | lam c b =>
      cases d with
      | body => exact ih (tree := b) ok atP
      | fn | arg => cases atP
    | app c f a =>
      cases d with
      | body => cases atP
      | fn => exact ih (tree := f) ok.1 atP
      | arg => exact ih (tree := a) ok.2 atP

private theorem selected_result {trace : Steps g n (initial g root) ⟨[],[tree]⟩} : Selected tree := by
  have along {before after : State g} {k : Nat} (steps : Steps g k before after) :
      (∀ t ∈ before.values, Selected t) → (∀ t ∈ after.values, Selected t) := by
    induction steps with
    | refl => exact id
    | cons step _ ih => exact fun old => ih (selected_next step old)
  exact along trace (by simp [initial]) _ (by simp)

omit [DecidableEq N] [DecidableEq B] [DecidableEq W] in
private theorem at_cursor {kind : AccessKind} (c : Cursor g kind) :
    accessKind g c.path = some kind ∧ c.path.getLast? = some (g.wire (.inl c.arrival)) ∧
    portKind (g.label c.arrival.1).sort c.arrival.2 = some kind ∧ c.output = c.input := by
  have h := scanOne_terminal_sound g c.departure c.arrival kind c.input c.output c.actual
  have last : c.path.getLast? = some c.departure := by simp [Cursor.path]
  refine ⟨by simp only [accessKind,last,Option.bind_some,h.1]; exact h.2.1,?_,h.2.1,h.2.2⟩
  rw [last,← h.1,Lamping.Graph.Pairing.involutive]

private theorem sub_observes (native : FanControls g) (sub : Tree g) (ok : Selected sub)
    (framed : Physical.CursorFramed root sub.cursor.2) : Observes g sub.cursor.2.path (syntaxShape sub.erase) := by
  cases sub with
  | app c f a => exact ⟨(at_cursor c).1,trivial⟩
  | lam c b => exact ⟨(at_cursor c).1,trivial⟩
  | var c k =>
    have ⟨kind,finish,port,out⟩ := at_cursor c
    change binderCandidates g c.frames c.arrival.1 c.path c.output = [k] at ok
    change FramedPath g root [] c.path c.input c.frames at framed
    rw [← out] at framed
    exact ⟨kind,FramedPath.candidate_binding_suffix g framed c.arrival finish port k (by simp [ok]),
      fun j bound => List.mem_singleton.mp (ok ▸ suffix_candidate native framed c.arrival finish bound)⟩

end Execution

private def Covered (g : Lamping.Graph.Net AG.signature N B W) (root : B) (t : Lambda.Term) : Prop :=
  ∀ pos : Lambda.Position t, ∃ (access : AG.RootAccess g root) (output : Context),
    Labelling g access.val Context.empty output ∧ Corresponds g access.val t pos

private theorem coverage [DecidableEq N] [DecidableEq B] [DecidableEq W] (native : FanControls g)
    (steps : Steps g n (initial g root) ⟨[],[tree]⟩) : Covered g root tree.erase := by
  intro pos
  obtain ⟨t,atTerm⟩ := Option.isSome_iff_exists.mp pos.property
  have found := tree.nodeAt_erase pos.val
  rw [atTerm] at found
  obtain ⟨sub,atSub,rfl⟩ := Option.map_eq_some_iff.mp found
  have located : tree.cursorAt pos.val = some sub.cursor := by simp [Tree.cursorAt,atSub]
  have framed := Physical.initial_cursor_framed steps located
  let access := Physical.initial_cursor_access steps located
  exact ⟨access,_,framed.labels,WordStack.initial_terminal_cursor_word steps located,_,atTerm,
    sub_observes native sub (selected_at (selected_result (trace := steps)) atSub) framed⟩

private theorem at_position (native : FanControls g) (covered : Covered g root t)
    (x : AG.RootAccess g root) (pos : Lambda.Position t) (atWord : accessWord g x.val = pos.val) :
    (∃ c, Labelling g x.val Context.empty c) ∧ Corresponds g x.val t pos := by
  obtain ⟨y,output,empty,path⟩ := covered pos
  obtain ⟨a,b,labels⟩ := x.property.1.1
  have same : x.val = y.val := labels.forward_access_word_unique x.property.1.2
    (arbitrary_input native empty a) y.property.1.2 (x.property.2.1.trans y.property.2.1.symm)
    (atWord.trans path.1.symm) x.property.2.2 y.property.2.2
  exact same ▸ ⟨⟨_,empty⟩,path⟩

private theorem child_exists {kind : Kind} {ctx child : Port kind} {step : Lambda.Step}
    (roles : SyntaxChildPorts kind ctx child step) (u : Lambda.Term)
    (atParent : portKind kind ctx = some (syntaxShape u).kind) : ∃ v, Lambda.subtermAt u [step] = some v := by
  cases roles <;> cases u <;> simp_all [portKind,syntaxShape,AccessShape.kind,Lambda.subtermAt,appCtx]

/-- Any incoming root access can be run from the empty input. Only paths
    already read by the physical machine need to be relabelled. -/
private theorem every_access (native : FanControls g) (covered : Covered g root t) (x : AG.RootAccess g root) :
    ∃ output, Labelling g x.val Context.empty output := by
  have walk : ∀ rev : Lambda.Path, ∀ y : AG.RootAccess g root, accessWord g y.val = rev.reverse →
      (Lambda.subtermAt t rev.reverse).isSome := by
    intro rev
    induction rev with
    | nil => intro y _; cases t <;> rfl
    | cons d rev ih =>
      intro y word
      have whole : accessWord g y.val = rev.reverse ++ [d] := by simpa using word
      obtain ⟨parent,_,_,_,_,roles,parentWord,finish,_⟩ := y.before_syntax_token rev.reverse d whole
      let p : Lambda.Position t := ⟨rev.reverse,ih parent parentWord⟩
      obtain ⟨_,_,u,found,obs⟩ := at_position native covered parent p parentWord
      have atKind := obs.1
      unfold accessKind at atKind
      rw [finish] at atKind
      simp only [Option.bind_some,Lamping.Graph.Pairing.involutive] at atKind
      obtain ⟨v,child⟩ := child_exists roles u atKind
      change Lambda.subtermAt t rev.reverse = some u at found
      simpa only [List.reverse_cons,Lambda.subtermAt_append,found,Option.bind_some,child] using (show (some v).isSome from rfl)
  apply (at_position native covered x ⟨accessWord g x.val,?_⟩ rfl).1
  have h := walk (accessWord g x.val).reverse x (by simp)
  simpa only [List.reverse_reverse] using h

private theorem cast_role (actual : Lamping.Graph.Label AG.signature) (op : Op) (i : Nat)
    (p : Port actual.sort) (q : Port (.op op)) (lab : actual = AG.label op i) (port : HEq p q) :
    portKind actual.sort p = portKind (.op op) q := by
  subst actual
  cases eq_of_heq port
  rfl

private theorem incoming_kind {e : AG.Endpoint g} (role : AtProperRole g root e r l) (incoming : r.incoming)
    (finish : es.getLast? = some (g.wire e)) : ∃ kind, accessKind g es = some kind := by
  unfold accessKind
  rw [finish]
  simp only [Option.bind_some,Lamping.Graph.Pairing.involutive]
  cases role with
  | root | appFun | appArg | lamBody => exact incoming.elim
  | appCtx n p i lab port => exact ⟨.app,cast_role _ .app _ p appCtx lab port⟩
  | lamCtx n p i lab port => exact ⟨.lam,cast_role _ .lam _ p (.inl ()) lab port⟩
  | lamBind n p i lab port => exact ⟨.var,cast_role _ .lam _ p lamBind lab port⟩

private theorem root_inputs (native : FanControls g) (covered : Covered g root t) : RootInputs g root := by
  intro es a b end_ role width labels forward starts finish proper incoming request
  let access : AG.RootAccess g root := ⟨es,⟨⟨a,b,labels⟩,forward⟩,starts,incoming_kind proper incoming finish⟩
  obtain ⟨output,empty⟩ := every_access native covered access
  exact ⟨_,arbitrary_input native empty request⟩

private theorem var_kind {kind : Kind} {p : Port kind} (sort : kind = .op .lam) (bindRole : HEq p lamBind) :
    portKind kind p = some .var := by subst kind; cases eq_of_heq bindRole; rfl

private theorem var_suffix {access : AG.RootAccess g root} (matching : Matches g root t)
    (kind : accessKind g access.val = some .var) : ∃ k, BindingSuffix g access.val k := by
  obtain ⟨_,corr,_⟩ := matching
  obtain ⟨_,u,_,obs⟩ := corr access
  have eq := Option.some.inj (obs.1.symm.trans kind)
  cases u with
  | var k => exact ⟨k,obs.2.1⟩
  | app | lam => cases eq

private theorem transparent (native : FanControls g) (covered : Covered g root t) (matching : Matches g root t) :
    Transparency g root := by
  intro es a b n ctx body bind sort ctxRole _ bindRole starts finish forward labels
  have kind : accessKind g es = some .var := by
    unfold accessKind
    rw [finish]
    simp only [Option.bind_some,Lamping.Graph.Pairing.involutive]
    exact var_kind sort bindRole
  let access : AG.RootAccess g root := ⟨es,⟨⟨a,b,labels⟩,forward⟩,starts,.var,kind⟩
  obtain ⟨out,empty⟩ := every_access native covered access
  obtain ⟨k,suf⟩ := var_suffix (access := access) matching kind
  obtain ⟨pre,loop,old,seam,final,binding,oldCtx,split,oldRole,preLast,prior,_⟩ := suf
  change es = pre ++ loop at split
  have actual := same_binder binding (pre := pre) (split ▸ finish)
  cases actual
  have ctxEq := eq_of_heq (oldRole.trans ctxRole.symm)
  subst oldCtx
  obtain ⟨middle,before,after,shell⟩ := empty_seam native binding ctx preLast prior
    (split ▸ empty : Labelling g (pre ++ loop) Context.empty out)
  have endEq := (arbitrary_input native empty a).output_unique labels
  subst b
  let selected : BindingLoop g loop (change a 0 middle) (change a 0 out) :=
    { binding with proper := labelling native a after, shell := (shell_iff a ..).mpr shell }
  exact ⟨pre,loop,_,selected,split,rfl,preLast,arbitrary_input native before a⟩

/-- Complete empty-input cursor coverage gives both root invariants. The
    binding observation for each variable includes all competing suffixes. -/
theorem of_root_observations (native : FanControls g)
    (observed : ∀ pos : Lambda.Position t, ∃ (a : AG.RootAccess g root) (b : Context),
      Labelling g a.val Context.empty b ∧ Corresponds g a.val t pos) :
    RootInputs g root ∧ Transparency g root ∧ Matches g root t := by
  have inputs := root_inputs native observed
  have matching := inputs.matches_of_observation_coverage fun pos => by
    obtain ⟨a,_,_,corr⟩ := observed pos
    exact ⟨a,corr⟩
  exact ⟨inputs,transparent native observed matching,matching⟩

/-- The physical lambda at the beginning of each variable's suffix occurs
    strictly above that variable in the read term. -/
theorem matched_closed (matching : Matches g root t) : Lambda.Closed t := by
  have scopedAt (u : Lambda.Term) (base : Nat)
      (variables : ∀ p k, Lambda.subtermAt u p = some (.var k) → k < base + Lambda.binderDepth p) :
      Lambda.Scoped base u := by
    induction u generalizing base with
    | var k => simpa only [Lambda.binderDepth,Nat.add_zero] using variables [] k rfl
    | app fn arg hf ha =>
      exact ⟨hf base (fun p i seen => variables (.fn :: p) i seen),
        ha base (fun p i seen => variables (.arg :: p) i seen)⟩
    | lam body ih =>
      apply ih (base+1)
      intro p k seen
      have before := variables (.body :: p) k seen
      simp only [Lambda.binderDepth] at before
      omega
  apply scopedAt t 0
  intro p k seen
  let pos : Lambda.Position t := ⟨p,by simp [seen]⟩
  obtain ⟨a,word,_,_,_⟩ := Matches.observation _ matching pos
  change accessWord g a.val = p at word
  obtain ⟨parent,loop,_,_,_,_,_,_,_,_,_,_,_,address,index⟩ :=
    matching.variable_binding_access a (by simpa only [word] using seen)
  rw [←word,address,Lambda.binderDepth_append,Lambda.binderDepth,index]
  omega

/-- On graphs with only native control operations, the actual successful
    run determines the full rooted semantic domain at arbitrary lambda widths. -/
theorem run_semantics [DecidableEq N] [DecidableEq B] [DecidableEq W] (native : FanControls g)
    (run : readbackFuel g root k = .done t) :
    RootInputs g root ∧ Transparency g root ∧ Matches g root t := by
  have erased := OccurrenceData.fuel_erase g k (initial g root)
  change _ = readbackFuel g root k at erased
  rw [run] at erased
  cases done : OccurrenceData.fuel g k (initial g root) with
  | failed | exhausted => rw [done] at erased; cases erased
  | done tree =>
    rw [done] at erased
    cases MachineRun.done.inj erased
    obtain ⟨_,steps⟩ := Unbounded.fuel_done_steps done
    have cover := coverage native steps
    exact of_root_observations native cover

/-- Reassign just the scope width of each physical lambda. Node names, all
    fan indices, port sorts, wire names, and the complete pairing are inherited. -/
def withScopes (g : Lamping.Graph.Net AG.signature N B W) (width : N → Nat) :
    Lamping.Graph.Net AG.signature N B W where
  label n := ⟨(g.label n).sort,if (g.label n).sort = .op .lam then width n else (g.label n).index⟩
  wire := g.wire

theorem scopes_wire (width : N → Nat) (e : AG.Endpoint g) : (withScopes g width).wire e = g.wire e := rfl

theorem scopes_fan (width : N → Nat) (n : N) (tag : (g.label n).sort = .op .fan) :
    ((withScopes g width).label n).index = (g.label n).index := by
  simp only [withScopes,tag,if_neg (by decide : Kind.op .fan ≠ .op .lam)]

open LampingReadbackConstruction (Component)

private theorem component_controls [DecidableEq K] (c : Component K) (ok : c.checked = true) :
    FanControls (c.asNet ok) := by
  intro n
  let tag := (c.rows[n.val].label.map Prod.fst).getD Tag.eraNeg
  let kind : Tag → Kind := fun
    | .lam => .op .lam | .app | .lapp => .op .app
    | .dupPos | .dupNeg => .op .fan | _ => .garbage
  change kind tag ≠ .op .cro ∧ kind tag ≠ .op .bra
  cases tag <;> decide

/-- The retained wire graph with any fixed assignment of lexical widths has
    full AG matching precisely on the effective readback domain. Each successful
    output has complete address coverage, including the unique binding suffix. -/
theorem scoped_component [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (width : c.Node → Nat) (t : Lambda.Term) :
    let net := ExecutableNet.ofNet (withScopes (c.asNet ok) width)
    (∃ fuel, net.runFuel () fuel = .done t) ↔
      RootInputs net.graph.net () ∧ Transparency net.graph.net () ∧ Matches net.graph.net () t := by
  let g := withScopes (c.asNet ok) width
  let net := ExecutableNet.ofNet g
  change (∃ fuel, net.runFuel () fuel = .done t) ↔ _
  constructor
  · rintro ⟨k,run⟩
    exact run_semantics (g := g) (component_controls c ok) run
  · rintro ⟨inputs,clear,matching⟩
    exact readbackFuel_terminates (g := g) matching inputs clear

open LampingPublicCriterion (TerminalGraph)

theorem translated_controls {graph : TerminalGraph} {net : ExecutableNet Unit}
    (translated : LampingReadbackConstruction.translate graph = some net) : FanControls net.graph.net := by
  unfold LampingReadbackConstruction.translate at translated
  dsimp only at translated
  split at translated <;> try contradiction
  unfold LampingReadbackConstruction.Component.translate at translated
  split at translated <;> try contradiction
  cases Option.some.inj translated
  exact component_controls (LampingReadbackConstruction.componentOf graph) (by assumption)

/-- The public adapter draws its fan levels from producer keys. Whenever its
    own bounded machine returns a value, the same physical graph satisfies
    the upstream invariants and the unbounded semantic readback equals it. -/
theorem retained_semantics (graph : TerminalGraph) (seen : LampingReadbackConstruction.retainedRead graph k = some t) :
    ∃ net : ExecutableNet Unit, LampingReadbackConstruction.translate graph = some net ∧
      ∃ domain : ReadbackDomain net.graph.net (), Matches net.graph.net () t ∧ net.readback () domain = t := by
  cases translated : LampingReadbackConstruction.translate graph with
  | none => simp [LampingReadbackConstruction.retainedRead,translated] at seen; contradiction
  | some net =>
    have controls := translated_controls translated
    letI := net.nodeEquality
    letI := net.wireEquality
    have actual : net.runFuel () k = .done t := by
      unfold LampingReadbackConstruction.retainedRead at seen
      rw [translated] at seen
      change (match net.runFuel () k with | .done u => some u | _ => none) = some t at seen
      cases result : net.runFuel () k <;> rw [result] at seen <;> cases seen <;> rfl
    obtain ⟨inputs,clear,matching⟩ := run_semantics controls actual
    let domain : ReadbackDomain net.graph.net () := ⟨inputs,clear,t,matching⟩
    exact ⟨net,rfl,domain,matching,net.readback_eq_of_matches () domain matching⟩

end S8S10.PortOrigin.NativeTerminalSemanticCorrespondence
