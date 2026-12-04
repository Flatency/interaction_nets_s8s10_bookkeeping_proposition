import S8S10.RetainedAddressCriterion
import S8S10.FrozenHeadGraphStep
import S8S10.ErasureRegion
import S8S10.DemandSkeletonTransport
import S8S10.AffineSchedules

namespace S8S10.PortOrigin.RetainedRootTransport

open DemandTransparentRead (readAt view)
open FanNativeWires (Regular)
open Readback (View)

private def layer (n : Nat) : Tag → Nat → View
  | .lam,0 => .abstraction n
  | .lam,1 => .binder n
  | .app,2 => .application (.port n 0) (.port n 1)
  | .lapp,0 => .application (.port n 2) (.port n 1)
  | .dupNeg,1 | .dupNeg,2 => .follow (.port n 0)
  | .frc,0 | .nfrcPos,0 | .nfrcNeg,0 => .follow (.port n 1)
  | .frc,1 | .nfrcPos,1 | .nfrcNeg,1 => .follow (.port n 0)
  | _,_ => .stuck

private theorem layer_eq (reg : Regular g) (w : g.HasWire s (.port n k)) (live : (n,tag) ∈ g.nodes) :
    view g s = layer n tag k := by
  have mate := ReadbackSockets.mate_of_wire reg w
  have atNode := ReadbackSockets.label_of_mem reg live
  cases tag <;> rcases k with _|_|_|k <;>
    simp only [view,Readback.view,mate,atNode] <;> rfl

private theorem locate (reg : Regular g) (hit : readAt g (fuel+1) env s = some v) :
    ∃ n slot tag, g.HasWire s (.port n slot) ∧ (n,tag) ∈ g.nodes ∧ view g s = layer n tag slot := by
  have non : view g s ≠ .stuck := by intro h; simp [readAt,h] at hit
  cases mate : Readback.mate g s with
  | none => exact (non (by simp [view,Readback.view,mate])).elim
  | some e =>
    cases e with
    | pin => exact (non (by simp [view,Readback.view,mate])).elim
    | port n k =>
      cases lab : Readback.label g n with
      | none => exact (non (by rcases k with _|_|k <;> simp only [view,Readback.view,mate,lab] <;> rfl)).elim
      | some t =>
        have w := PassiveReadNormal.mate_wire mate
        have m := PassiveReadNormal.label_live lab
        exact ⟨n,k,t,w,m,layer_eq reg w m⟩

private def Safe (P : Nat → Prop) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => P n

private def Inside (P : Nat → Prop) : View → Prop
  | .stuck => True
  | .binder n | .abstraction n => P n
  | .application p q => Safe P p ∧ Safe P q
  | .follow p => Safe P p

private theorem inside (yes : P n) (tag k) : Inside P (layer n tag k) := by
  cases tag <;> rcases k with _|_|_|k <;> first | trivial | exact ⟨yes,yes⟩

private structure Subterms (Q : Term → Prop) : Prop where
  body : ∀ {b}, Q (.lam b) → Q b
  children : ∀ {f a}, Q (.app f a) → Q f ∧ Q a

private theorem allTerms : Subterms (fun _ => True) := ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩

private theorem normalTerms : Subterms (fun t => t.normal = true) := by
  refine ⟨fun ok => ok,fun ok => ?_⟩
  have h := Bool.and_eq_true_iff.mp ok
  exact ⟨(Bool.and_eq_true_iff.mp h.1).2,h.2⟩

/-- Transfer a successful traversal when each visited cell keeps its
    incident wire and tag. The source-side success controls both subreads
    of an application and the enclosing binder stack. -/
private theorem transfer (src : Regular g) (dst : Regular h) (P : Nat → Prop) (sub : Subterms Q)
    (move : ∀ {fuel env s v n slot tag}, (∀ i ∈ env, P i) → Safe P s →
      Q v → readAt g (fuel+1) env s = some v → g.HasWire s (.port n slot) → (n,tag) ∈ g.nodes →
      P n ∧ h.HasWire s (.port n slot) ∧ (n,tag) ∈ h.nodes)
    (owners : ∀ i ∈ env, P i) (safe : Safe P s) (good : Q v) (hit : readAt g fuel env s = some v) :
    readAt h fuel env s = some v := by
  induction fuel generalizing env s v with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨n,slot,tag,w,mem,old⟩ := locate src hit
    obtain ⟨pn,w',mem'⟩ := move owners safe good hit w mem
    have eq := (layer_eq dst w' mem').trans old.symm
    have kept := old ▸ inside pn tag slot
    cases hv : view g s <;> simp only [hv,readAt,eq] at hit ⊢ <;> simp only [hv,Inside] at kept
    case stuck => contradiction
    case binder => exact hit
    case abstraction b =>
      obtain ⟨body,rd,rfl⟩ := Option.map_eq_some_iff.mp hit
      have owners' : ∀ i ∈ b :: env, P i := by
        intro i m
        rcases List.mem_cons.mp m with rfl|tail
        · exact kept
        · exact owners i tail
      simp only [ih owners' (show Safe P (.port b 2) from kept) (sub.body good) rd,Option.map_some]
    case application =>
      obtain ⟨fn,readFn,tail⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,readArg,rfl⟩ := Option.map_eq_some_iff.mp tail
      simp only [ih owners kept.1 (sub.children good).1 readFn,
        ih owners kept.2 (sub.children good).2 readArg,Option.bind_some,Option.map_some]
    case follow => exact ih owners kept good hit

private theorem noneraser (reg : Regular g) (hit : readAt g (fuel+1) env s = some v)
    (w : g.HasWire s (.port n k)) (m : (n,tag) ∈ g.nodes) : tag ≠ .eraPos ∧ tag ≠ .eraNeg := by
  have hv := layer_eq reg w m
  constructor <;> rintro rfl <;> simp [readAt,hv,layer] at hit

private theorem dead_principal (reg : Regular g) (w : g.HasWire (.port n 0) (.port e 0))
    (m : (e,tag) ∈ g.nodes) (era : tag = .eraPos ∨ tag = .eraNeg) (k : Nat) (env : List Nat) :
    readAt g k env (.port n 0) = none := by
  have hv := layer_eq reg w m
  rcases era with rfl|rfl <;> cases k <;> simp [readAt,hv,layer]

/-- On an auxiliary of the dying object a successful traversal must either
    have this exact lambda in its lexical environment or also read through
    its principal. Both possibilities are ruled out here. -/
private theorem cannot_enter (reg : Regular g) (m : (n,tag) ∈ g.nodes) (w : g.HasWire s (.port n slot))
    (aux : slot ≠ 0) (outside : n ∉ env) (dead : readAt g fuel env (.port n 0) = none)
    (hit : readAt g (fuel+1) env s = some v) : False := by
  have hv := layer_eq reg w m
  have missing := List.finIdxOf?_eq_none_iff.mpr outside
  cases tag <;> rcases slot with _|_|_|slot <;> first | exact aux rfl | simp [readAt,hv,layer,missing,dead] at hit

private theorem avoids_pair (reg : Regular g) (active : ActiveAt nativeSignature g i j a b)
    (erase : a = .eraPos ∨ b = .eraNeg) (safe : s.away i j) (envSafe : ∀ n ∈ env, n ≠ i ∧ n ≠ j)
    (hit : readAt g (fuel+1) env s = some v) (w : g.HasWire s (.port n k)) (m : (n,tag) ∈ g.nodes) :
    n ≠ i ∧ n ≠ j := by
  have notEra := noneraser reg hit w m
  have pp := active.2.2.2.2.2
  constructor
  · rintro rfl
    obtain rfl := reg.tag_eq active.2.1 m
    have aux : k ≠ 0 := by
      rintro rfl
      have eq := unique_mate reg.unique w.symm pp
      exact (show s ≠ .port j 0 from fun e => (e ▸ safe).2 rfl) eq
    have other := erase.resolve_left notEra.1
    exact cannot_enter reg m w aux (fun mem => (envSafe n mem).1 rfl)
      (dead_principal reg pp active.2.2.1 (.inr other) _ _) hit
  · rintro rfl
    obtain rfl := reg.tag_eq active.2.2.1 m
    have aux : k ≠ 0 := by
      rintro rfl
      have eq := unique_mate reg.unique w.symm pp.symm
      exact (show s ≠ .port i 0 from fun e => (e ▸ safe).1 rfl) eq
    have other := erase.resolve_right notEra.2
    exact cannot_enter reg m w aux (fun mem => (envSafe n mem).2 rfl)
      (dead_principal reg pp.symm active.2.1 (.inl other) _ _) hit

/-- Any native eraser interaction preserves the entire root read at the
    same fuel, including failure. The proof checks actual wire incidence
    and all enclosing binders, with no garbage-separation hypothesis. -/
theorem erase_at_fuel (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f u)
    (erase : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg) (fuel : Nat) :
    readAt u.net fuel [] (.pin 0) = readAt r.net fuel [] (.pin 0) := by
  have reg := Regular.of_wellFormed wf
  have reg' := Regular.of_wellFormed (fire.wellFormed wf)
  cases fire with
  | @fire i j a b patch active rule =>
    change a = .eraPos ∨ b = .eraNeg at erase
    apply Option.ext
    intro v
    constructor
    · apply transfer (s := .pin 0) (env := []) reg' reg (fun n => n < r.net.nextId) allTerms _ (by simp) trivial trivial
      intro k env s v n slot tag _ safe _ hit w m
      have non := noneraser reg' hit w m
      have old := ErasureRegion.old_node rule erase m non.1 non.2
      have low := r.net.lt_nextId_of_mem old
      exact ⟨low,ErasureRegion.reflect_wire wf active rule erase (by cases s <;> exact safe) low w,old⟩
    · apply transfer (s := .pin 0) (env := []) reg reg' (fun n => n ≠ i ∧ n ≠ j) allTerms _ (by simp) trivial trivial
      intro k env s v n slot tag owners safe _ hit w m
      have away : s.away i j := by cases s <;> exact safe
      have hn := avoids_pair reg active erase away owners hit w m
      exact ⟨hn,w.elim (fun x => .inl (contract_retains_wire x away hn))
        (fun x => .inr (contract_retains_wire x hn away)),contract_retains_node m hn.1 hn.2⟩

/-- Native steps covered by demand transport or the erasure theorem. -/
def preservesRoot (a : Action) : Bool :=
  AffineAdminPatch.shapePreserving a.positive a.negative || a.positive == .eraPos || a.negative == .eraNeg

/-- Demand steps may change traversal depth. Arbitrarily interleaving them
    with eraser propagation preserves and reflects every successful root. -/
theorem trace_roots (wf : r.net.WellFormed nativeSignature bd) (run : Schedule.Trace (RefFire o) fs r u)
    (steps : ∀ f ∈ fs, preservesRoot f.action = true) :
    DemandTransparentRead.ReadsRoot r.net v ↔ DemandTransparentRead.ReadsRoot u.net v := by
  induction run with
  | nil => rfl
  | @cons r f mid fs u fire tail ih =>
    apply Iff.trans _ (ih (fire.wellFormed wf) (fun e mem => steps e (.tail _ mem)))
    have head := steps f (.head _)
    simp only [preservesRoot,Bool.or_eq_true,beq_iff_eq] at head
    rcases or_assoc.mp head with shape|erase
    · exact DemandSkeletonTransport.read_iff (.cons fire .nil) wf
        (fun e h => List.mem_singleton.mp h ▸ shape)
    · simp only [DemandTransparentRead.ReadsRoot,DemandTransparentRead.ReadsAt,erase_at_fuel wf fire erase]

/-- Project the public retained graph to its native tags before reading a
    root constructor or a variable index at the requested address. -/
def query (g : LampingPublicCriterion.TerminalGraph) : AddressReadback.Query :=
  RetainedAddressCriterion.rootQuery (Readback.graphRoot? (Graph.mapLabels Cell.coreTag g))

private theorem bare (r : RefState) :
    Graph.mapLabels Cell.coreTag (LampingPublicCriterion.retained r) = graphOf r.net := by
  change graphOf ((TotalProducerPolicy.decorate r.net _).mapLabels Cell.coreTag) = _
  cases r with | mk net past =>
    cases net
    simp [TotalProducerPolicy.decorate,Net.mapLabels,List.map_map,Function.comp_def,Cell.coreTag,graphOf]

private theorem query_of_read (read : ReadsRoot r.net v) :
    query (LampingPublicCriterion.retained r) = RetainedAddressCriterion.rootQuery (some v) := by
  rw [query,bare,(Readback.graphRoot_spec (graphOf r.net) v).mp read]

/-- From any reachable checkpoint with an established source reduct and
    a physical root reading, complete any demand/erasure suffix. The actual
    halt supplies normality. One graph-only decoder answers all addresses. -/
theorem terminal (ct : t.Closed) (pre : Schedule.Trace (RefFire o) ps (refInit A t) r)
    (reduce : t.Reduces v) (read : DemandTransparentRead.ReadsRoot r.net v)
    (run : Schedule.Trace (RefFire o) fs r u) (steps : ∀ f ∈ fs, preservesRoot f.action = true)
    (stop : Schedule.Terminal (RefStep o) u) :
    t.NormalFormOf v ∧ query (LampingPublicCriterion.retained u) = RetainedAddressCriterion.rootQuery (some v) ∧
      AddressLampingPaths.Certificate t (query (LampingPublicCriterion.retained u)) := by
  have all := (pre.append run).steps
  have obs := (trace_roots (reference_compiled_wellFormed ct pre.steps) run steps).mp read
  have physical := (DemandTransparentTerminal.terminal_iff ct all stop).mp obs
  have nf : t.NormalFormOf v := ⟨reduce,DemandPhase.terminal_normal ct all stop physical⟩
  have eq := query_of_read physical
  exact ⟨nf,eq,(AddressLampingPaths.certificate_iff ct).mpr ⟨v,eq ▸ RetainedAddressCriterion.root_fits _,nf⟩⟩

open FrozenHeadBeta (source initial afterBeta)
open LampingProjection (encode)

private theorem head_read (ct : (source b x).Closed) :
    DemandTransparentRead.ReadsRoot (afterBeta b x).net (b.instantiate x) := by
  have native := FrozenHeadSubstitution.graph_input (b := b) (x := x) ct
  change Readback.readInput (afterBeta b x).net (Readback.fuelBound (afterBeta b x).net) =
    some (b.instantiate x) at native
  exact ⟨_,DemandTransparentRead.root_of_input native⟩

private theorem tail_of_halt (ct : (source b x).Closed) (run : Schedule.Trace (RefFire o) fs (initial b x) z)
    (stop : Schedule.Terminal (RefStep o) z) :
    Schedule.Trace (RefFire o) (fs.drop 2) (afterBeta b x) z := by
  obtain ⟨one,two⟩ := FrozenHeadSchedule.reference o ct
  rcases (one.trace two).mp run with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨tail,rfl,suffix⟩
  · exact (stop _ ⟨_,(FrozenHeadBeta.two_firings o ct).1⟩).elim
  · exact (stop _ ⟨_,(FrozenHeadBeta.two_firings o ct).2⟩).elim
  · exact suffix

/-- Any closed conservative head redex supplies the checkpoint without a
    readback premise, even if it duplicates or discards its argument. A
    genuine whole-net halt after the first beta identifies the contractum
    as a source normal form. All subsequent native actions are checked. -/
theorem head_certificate (ct : (source b x).Closed)
    (run : Schedule.Trace (RefFire o) fs (initial b x) z) (stop : Schedule.Terminal (RefStep o) z)
    (rest : ∀ f ∈ fs.drop 2, preservesRoot f.action = true) :
    (source b x).NormalFormOf (b.instantiate x) ∧
      query (LampingPublicCriterion.retained z) = RetainedAddressCriterion.rootQuery (some (b.instantiate x)) ∧
      AddressLampingPaths.Certificate (source b x) (query (LampingPublicCriterion.retained z)) := by
  exact terminal (t := source b x) (A := allLAPP) ct (FrozenHeadBeta.trace o ct).1
    (.step (.contract b x) (.refl _)) (head_read ct) (tail_of_halt ct run stop) rest stop

/-- The chosen upstream graph is the actual level-zero beta successor.
    Its access words and binding loops are compared with the retained
    native terminal at every address, including invalid queries. -/
theorem head_paths (ct : (source b x).Closed) :
    ∃ g, Lamping.AG.GraphStep (.beta 0) (Lamping.AG.ActualNet.initial (encode (source b x))) g ∧
      ∀ {o fs z}, Schedule.Trace (RefFire o) fs (initial b x) z → Schedule.Terminal (RefStep o) z →
        (∀ f ∈ fs.drop 2, preservesRoot f.action = true) →
        AddressLampingPaths.Normal g (.inl ()) ∧
        (∀ p sh, query (LampingPublicCriterion.retained z) p = some sh ↔ AddressLampingPaths.Shape g (.inl ()) p sh) ∧
        ∀ v owner, AddressLampingPaths.Binds (query (LampingPublicCriterion.retained z)) v owner ↔
          ∃ es, LampingBindingCursor.LexicalLoop g.net (.inl ()) v owner es := by
  obtain ⟨g,_,fire,matching⟩ := FrozenHeadGraphStep.graph_step ct
  refine ⟨g,fire,?_⟩
  intro o fs z run stop rest
  obtain ⟨nf,eq,_⟩ := head_certificate ct run stop rest
  have fit := eq ▸ RetainedAddressCriterion.root_fits (b.instantiate x)
  have covered := (AddressLampingPaths.covered_iff matching).mpr fit
  refine ⟨(AddressLampingPaths.normal_iff matching).mpr ((LampingProjection.betaNF_encode _).mpr nf.2),?_,?_⟩
  · intro p sh
    rw [eq,AddressLampingPaths.shape_iff matching]
    cases found : Lamping.Lambda.subtermAt (encode (b.instantiate x)) p <;>
      simp [RetainedAddressCriterion.rootQuery,found]
  · intro v owner
    exact (AddressLampingPaths.binds_iff matching covered).trans ((LampingProjection.accessBinds_iff _ _ matching).trans
      (LampingBindingCursor.binding_iff matching))

private theorem avoids_beta (reg : Regular g) (active : ActiveAt nativeSignature g i j .lam .app)
    (safe : s.away i j) (envSafe : ∀ n ∈ env, n ≠ i ∧ n ≠ j)
    (normal : v.normal = true) (hit : readAt g (fuel+1) env s = some v)
    (w : g.HasWire s (.port n k)) : n ≠ i ∧ n ≠ j := by
  have pp := active.2.2.2.2.2
  constructor
  · rintro rfl
    have hv := layer_eq reg w active.2.1
    have outside : n ∉ env := fun mem => (envSafe n mem).1 rfl
    cases k with
    | zero =>
      have eq := unique_mate reg.unique w.symm pp
      exact (show s ≠ .port j 0 from fun e => (e ▸ safe).2 rfl) eq
    | succ k =>
      cases k <;> simp [readAt,hv,layer,List.finIdxOf?_eq_none_iff.mpr outside] at hit
  · rintro rfl
    have hv := layer_eq reg w active.2.2.1
    rcases k with _ | _ | _ | k <;> simp only [readAt,hv,layer] at hit <;> try contradiction
    obtain ⟨fn,readFn,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨arg,_,rfl⟩ := Option.map_eq_some_iff.mp tail
    cases fuel with
    | zero => contradiction
    | succ k =>
      have fnView : view g (.port n 0) = .abstraction i := layer_eq reg pp.symm active.2.1
      simp only [readAt,fnView] at readFn
      obtain ⟨body,_,rfl⟩ := Option.map_eq_some_iff.mp readFn
      contradiction

/-- A native beta cannot consume any cell visited by a normal root read.
    A traversal that enters its APP would also read its function as a lambda.
    The same finite read therefore survives even when garbage still reduces. -/
theorem beta_normal_at_fuel (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f u)
    (lam : f.action.positive = .lam) (app : f.action.negative = .app)
    (normal : v.normal = true) (read : readAt r.net fuel [] (.pin 0) = some v) :
    readAt u.net fuel [] (.pin 0) = some v := by
  have reg := Regular.of_wellFormed wf
  have reg' := Regular.of_wellFormed (fire.wellFormed wf)
  cases fire with
  | @fire i j a b patch active rule =>
    change a = .lam at lam
    change b = .app at app
    subst a; subst b
    apply transfer reg reg' (fun n => n ≠ i ∧ n ≠ j) normalTerms _ (by simp) (s := .pin 0) trivial normal read
    intro k env s val n slot tag owners safe norm hit w m
    have away : s.away i j := by cases s <;> exact safe
    have kept := avoids_beta reg active away owners norm hit w
    exact ⟨kept,w.elim (fun x => .inl (contract_retains_wire x away kept))
      (fun x => .inr (contract_retains_wire x kept away)),contract_retains_node m kept.1 kept.2⟩

/-- A normal root survives any interleaving of beta, demand, and erasure,
    even when the input contains fans and some demand steps cross them. -/
theorem normal_trace (wf : r.net.WellFormed nativeSignature bd) (run : Schedule.Trace (RefFire o) fs r u)
    (steps : ∀ f ∈ fs, preservesRoot f.action = true ∨ f.action.positive = .lam ∧ f.action.negative = .app)
    (normal : v.normal = true) (read : DemandTransparentRead.ReadsRoot r.net v) : DemandTransparentRead.ReadsRoot u.net v := by
  induction run with
  | nil => exact read
  | @cons r f mid fs u fire tail ih =>
    apply ih (fire.wellFormed wf) (fun e mem => steps e (.tail _ mem))
    rcases steps f (.head _) with shape | ⟨lam,app⟩
    · exact (trace_roots wf (.cons fire .nil) (fun e hit => List.mem_singleton.mp hit ▸ shape)).mp read
    · obtain ⟨fuel,seen⟩ := read
      exact ⟨fuel,beta_normal_at_fuel wf fire lam app normal seen⟩

/-- On a fan-free graph every native rule preserves an already normal
    transparent root. Extra beta steps and eraser interactions elsewhere
    need no annotation or choice of scheduling policy. -/
theorem fan_free_normal (wf : r.net.WellFormed nativeSignature bd) (free : FanFree r.net)
    (run : Schedule.Trace (RefFire o) fs r u) (normal : v.normal = true)
    (read : DemandTransparentRead.ReadsRoot r.net v) : DemandTransparentRead.ReadsRoot u.net v := by
  apply normal_trace wf run _ normal read
  clear read wf normal
  induction run with
  | nil => simp
  | @cons r f mid fs u fire tail ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|later
    · cases fire with
      | @fire i j a b patch active chosen =>
        obtain ⟨p,n⟩ := free i a active.2.1
        obtain ⟨p',n'⟩ := free j b active.2.2.1
        have left := active.2.2.2.1
        have right := active.2.2.2.2.1
        cases a <;> cases b <;> first | contradiction | exact .inl rfl | exact .inr ⟨rfl,rfl⟩
    · exact ih (FanFree.fire free fire).1 e later

/-- Any conservative affine root redex whose contractum is normal has a
    correct retained terminal on every schedule, with no restriction on
    the subsequent native actions. The result follows from the first real
    substitution, then normal-root preservation across the entire suffix. -/
theorem affine_head (ct : (source b x).Closed) (aff : (source b x).Affine)
    (normal : (b.instantiate x).normal = true) (run : Schedule.Trace (RefFire o) fs (initial b x) z)
    (stop : Schedule.Terminal (RefStep o) z) :
    query (LampingPublicCriterion.retained z) = RetainedAddressCriterion.rootQuery (some (b.instantiate x)) ∧
      AddressLampingPaths.Certificate (source b x) (query (LampingPublicCriterion.retained z)) := by
  have head := (FrozenHeadBeta.trace o ct).1
  have wf := reference_compiled_wellFormed ct head.steps
  have free := (FanFree.trace (aff.fanFree allLAPP) head).1
  have read := fan_free_normal wf free (tail_of_halt ct run stop) normal (head_read ct)
  have seen := (DemandTransparentTerminal.terminal_iff ct run.steps stop).mp read
  have eq := query_of_read seen
  refine ⟨eq,(AddressLampingPaths.certificate_iff ct).mpr ⟨_,eq ▸ RetainedAddressCriterion.root_fits _,?_⟩⟩
  exact ⟨.step (.contract b x) (.refl _),normal⟩

/-- On an affine input, one finite physical reading of a normal term
    determines the whole-net result on *every* maximal execution, including
    schedules which never visit that checkpoint. The hypothesis says nothing
    about a source result or terminal readback. -/
theorem affine_checkpoint (ct : t.Closed) (aff : t.Affine)
    (pre : Schedule.Trace (RefFire o) fs (refInit A t) r) (normal : v.normal = true)
    (read : DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n ≤ 6 * (compileRoot A t).nodes.length, ∀ o' out,
      Schedule.MaximalRun (RefStep o') (refInit A t) out →
      ∃ z, out = some (n,z) ∧ Readback.graphRoot? (graphOf z.net) = some v ∧
        query (LampingPublicCriterion.retained z) = RetainedAddressCriterion.rootQuery (some v) := by
  let bound := 6 * (compileRoot A t).nodes.length
  have bounded (k : Nat) (u : RefState) (tail : Schedule.Steps (RefStep o) k r u) : k ≤ bound := by
    obtain ⟨es,path,len⟩ := tail.labels
    have count := AffinePotential.affine_steps ct aff (pre.append path).steps
    simp only [List.length_append,len] at count
    exact Nat.le_trans (Nat.le_add_left ..) count
  obtain ⟨z,finished⟩ := ReferenceDriver.finish_of_bound bounded
  obtain ⟨⟨_,_,rest⟩,halt⟩ := ReferenceDriver.sound finished
  obtain ⟨es,suffix,_⟩ := rest.labels
  have full := pre.append suffix
  have off := (FanFree.trace (aff.fanFree A) full).2
  have fixed := (FanFree.trace_iff (aff.fanFree A) o (FixedReference.oracle false)).mp full
  have stopped := (ref_terminal_iff (FixedReference.oracle false) _).mpr ((ref_terminal_iff o _).mp halt)
  have atEnd := fan_free_normal (reference_compiled_wellFormed ct pre.steps) (FanFree.trace (aff.fanFree A) pre).1
    suffix normal read
  have root := (Readback.graphRoot_spec (graphOf z.net) v).mp
    ((DemandTransparentTerminal.terminal_iff ct full.steps halt).mp atEnd)
  refine ⟨(fs ++ es).length,AffinePotential.affine_steps ct aff full.steps,?_⟩
  intro o' out run
  obtain ⟨u,_,eq,_,same,_⟩ := FanFreeDescent.maximal (compileRoot_wellFormed A t ct) fixed stopped off run
  have result : Readback.graphRoot? (graphOf u.net) = some v := same ▸ root
  exact ⟨u,eq,result,query_of_read ((Readback.graphRoot_spec _ _).mpr result)⟩

/-- One actual root substitution gives an address certificate on every
    maximal schedule of this class, with the affine native step bound. -/
theorem affine_schedules (ct : (source b x).Closed) (aff : (source b x).Affine)
    (normal : (b.instantiate x).normal = true) :
    ∃ n ≤ 6 * (compileRoot allLAPP (source b x)).nodes.length, ∀ o out,
      Schedule.MaximalRun (RefStep o) (initial b x) out → ∃ z, out = some (n,z) ∧
        Readback.graphRoot? (graphOf z.net) = some (b.instantiate x) ∧
        AddressLampingPaths.Certificate (source b x) (query (LampingPublicCriterion.retained z)) := by
  have head := (FrozenHeadBeta.trace (FixedReference.oracle false) ct).1
  obtain ⟨n,bound,all⟩ := affine_checkpoint ct aff head normal (head_read ct)
  refine ⟨n,bound,fun o out run => ?_⟩
  obtain ⟨z,eq,read,queries⟩ := all o out run
  exact ⟨z,eq,read,(AddressLampingPaths.certificate_iff ct).mpr
    ⟨_,queries ▸ RetainedAddressCriterion.root_fits _,.step (.contract b x) (.refl _),normal⟩⟩

/-- A successful ordinary read never visits an active positive fan. Nor
    can it enter its negative partner through an auxiliary and continue
    through the blocked principal. Every wire it did visit survives any
    RHS selected at this meeting, including either fan/fan answer. -/
theorem positive_fan_at_fuel (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f u)
    (fan : f.action.positive = .dupPos) (seen : readAt r.net fuel [] (.pin 0) = some v) :
    readAt u.net fuel [] (.pin 0) = some v := by
  have reg := Regular.of_wellFormed wf
  have dest := Regular.of_wellFormed (fire.wellFormed wf)
  cases fire with
  | @fire i j a b patch active selected =>
    change a = .dupPos at fan
    subst a
    apply transfer (s := .pin 0) (env := []) reg dest (fun n => n ≠ i ∧ n ≠ j) allTerms _ (by simp) trivial trivial seen
    intro k env s value n slot tag owners safe _ hit w m
    have away : s.away i j := by cases s <;> exact safe
    have hi : n ≠ i := by
      rintro rfl
      obtain rfl := reg.tag_eq active.2.1 m
      have blocked := layer_eq reg w active.2.1
      rcases slot with _|_|_|s <;> simp [readAt,blocked,layer] at hit
    have hj : n ≠ j := by
      rintro rfl
      have paired := active.2.2.2.2.2
      have aux : slot ≠ 0 := by
        rintro rfl
        have eq := unique_mate reg.unique w.symm paired.symm
        exact (show s ≠ .port i 0 from fun h => (h ▸ away).1 rfl) eq
      have blocked := layer_eq reg paired.symm active.2.1
      have dead : readAt r.net k env (.port n 0) = none := by cases k <;> simp [readAt,blocked,layer]
      exact cannot_enter reg m w aux (fun mem => (owners n mem).2 rfl) dead hit
    exact ⟨⟨hi,hj⟩,w.elim (fun h => .inl (contract_retains_wire h away ⟨hi,hj⟩))
      (fun h => .inr (contract_retains_wire h ⟨hi,hj⟩ away)),contract_retains_node m hi hj⟩

end S8S10.PortOrigin.RetainedRootTransport
