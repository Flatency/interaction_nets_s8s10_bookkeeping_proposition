import S8S10.FrozenHeadSchedule
import S8S10.IdentityOperandReduction
import S8S10.FixedReference

namespace S8S10.FrozenResidualTransfer

open FrozenHeadBeta
open Schedule (Trace Steps Terminal)
open FixedReference (WF)
open RepresentativeFire (Names PortsDeclared)
open PortOrigin.LampingFrozenCompleteness (Halts)

/-- Distinguish the two actual interacting cells in the entire pre-net.
    Both marks survive changes of node names, table order and wire orientation. -/
abbrev SiteGraph := Graph (Tag × Bool × Bool)

private def marked (g : Net Tag) (p n : Nat) : Net (Tag × Bool × Bool) :=
  ⟨g.nodes.map (fun (i,t) => (i,t,i == p,i == n)),g.wires⟩

def site (g : Net Tag) (p n : Nat) : SiteGraph := graphOf (marked g p n)

def observation (f : Frame) : SiteGraph × Action :=
  (site f.before f.positiveId f.negativeId,f.action)

private theorem mark_rename (g : Net Tag) (e : Names) (p n : Nat) :
    site (g.renameNodes e.name) (e.name p) (e.name n) = site g p n := by
  have lift (x y : Nat) : (e.name x == e.name y) = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp [e.injective.eq_iff]
  have eq : marked (g.renameNodes e.name) (e.name p) (e.name n) =
      (marked g p n).renameNodes e.name := by
    simp [marked,Net.renameNodes,List.map_map,Function.comp_def,lift]
  exact (congrArg graphOf eq).trans (graphOf_rename _ _ _ e.left e.right).symm

private def SiteStep (g : Net Tag) (point : SiteGraph) (a b : Tag) (rhs : Net Tag) (out : Graph Tag) :=
  ∃ p n, ActiveAt nativeSignature g p n a b ∧ site g p n = point ∧
    graphOf (contract nativeSignature g p n a b rhs) = out

private theorem present (change : Presentation g h) (decl : PortsDeclared g)
    (typed : PortsDeclared rhs) (step : SiteStep g point a b rhs out) : SiteStep h point a b rhs out := by
  obtain ⟨i,j,active,rfl,rfl⟩ := step
  cases change with
  | rename f inv l r =>
    let names : Names := ⟨f,inv,l,r⟩
    obtain ⟨apart,ma,mb,sa,sb,wire⟩ := active
    refine ⟨f i,f j,⟨fun eq => apart (names.injective eq),List.mem_map.mpr ⟨_,ma,rfl⟩,
      List.mem_map.mpr ⟨_,mb,rfl⟩,sa,sb,?_⟩,mark_rename _ names _ _,?_⟩
    · exact wire.imp (fun m => List.mem_map.mpr ⟨_,m,rfl⟩) (fun m => List.mem_map.mpr ⟨_,m,rfl⟩)
    · exact RepresentativeFire.contract_rename _ _ _ names _ _ _ _ decl typed ma mb
  | order ns ws =>
    exact ⟨i,j,RepresentativeLift.active_order ns ws active,
      Quot.sound (.order (ns.map _).symm ws.symm),
      (ContractPresentation.contract_order _ _ _ _ _ _ ns ws).symm⟩
  | flip x y rest eq =>
    exact ⟨i,j,RepresentativeLift.active_flip eq active,
      (Quot.sound (Presentation.flip (marked g i j) x y rest eq)).symm,
      (ContractPresentation.contract_flip _ _ _ _ _ _ _ x y rest eq).symm⟩

/-- The same marked interaction can be found in every representative, with
    the same entire successor graph for the specified local patch. -/
theorem relocate (same : graphOf g = graphOf h) (decl : PortsDeclared h) (typed : PortsDeclared rhs)
    (atSite : ActiveAt nativeSignature g i j a b) :
    ∃ p n, ActiveAt nativeSignature h p n a b ∧ site h p n = site g i j ∧
      graphOf (contract nativeSignature h p n a b rhs) =
        graphOf (contract nativeSignature g i j a b rhs) := by
  let P := fun z => SiteStep z (site g i j) a b rhs (graphOf (contract nativeSignature g i j a b rhs))
  let test : Graph Tag → Prop := Quot.lift (fun z => PortsDeclared z → P z) (by
    intro z u pres
    have back := RepresentativeLift.presentation_back pres
    exact propext ⟨fun ok d => present pres (RepresentativeLift.declared_forward back d) typed
      (ok (RepresentativeLift.declared_forward back d)),fun ok d => present back
      (RepresentativeLift.declared_forward pres d) typed (ok (RepresentativeLift.declared_forward pres d))⟩)
  have first : test (graphOf g) := fun _ => ⟨i,j,atSite,rfl,rfl⟩
  rw [same] at first
  exact first decl

/-- An oracle may retain an arbitrary memory of actual pointed pre-graphs
    and actions, and inspect the two currently distinguished participants. -/
structure Policy (M : Type) where
  start : M
  update : M → SiteGraph × Action → M
  answer : M → SiteGraph → Bool

def Policy.memory (P : Policy M) : List Frame → M
  | [] => P.start
  | f :: past => P.update (P.memory past) (observation f)

def Policy.oracle (P : Policy M) : Oracle := fun r p n => P.answer (P.memory r.past) (site r.net p n)

def Policy.Related (P : Policy M) (r s : RefState) : Prop :=
  graphOf r.net = graphOf s.net ∧ P.memory r.past = P.memory s.past

theorem Policy.replay_step (P : Policy M) (same : P.Related r s) (wf : WF s)
    (fire : RefFire P.oracle r f u) :
    ∃ g v, RefFire P.oracle s g v ∧ observation g = observation f ∧ P.Related u v := by
  cases fire with
  | @fire i j a b rhs live rule =>
    obtain ⟨p,n,there,mark,last⟩ := relocate same.1 (.of_wellFormed wf)
      (.of_wellFormed (nativeRhs_valid _ _ _ _ rule)) live
    have answer : P.oracle s p n = P.oracle r i j := by simp only [Policy.oracle,← same.2,mark]
    have chosen : nativeRhs (P.oracle s p n) a b = some rhs := answer ▸ rule
    have obs : observation (frameOf P.oracle s p n a b) = observation (frameOf P.oracle r i j a b) := by
      simp only [observation,frameOf,answer,mark]
    exact ⟨_,_,RefFire.fire there chosen,obs,last.symm,by simp only [Policy.memory,obs,same.2]⟩

/-- Replay any finite suffix on another presentation. The actual frames
    generated on the new side retain its own names and its entire initial log. -/
theorem Policy.replay (P : Policy M) (same : P.Related r s) (wf : WF s)
    (run : Trace (RefFire P.oracle) fs r u) :
    ∃ gs v, Trace (RefFire P.oracle) gs s v ∧ gs.map observation = fs.map observation ∧ P.Related u v := by
  induction run generalizing s with
  | nil => exact ⟨[],s,.nil,rfl,same⟩
  | cons edge _ ih =>
    obtain ⟨g,v,step,obs,next⟩ := P.replay_step same wf edge
    obtain ⟨gs,z,tail,views,last⟩ := ih next (FixedReference.wellFormed wf step)
    exact ⟨g :: gs,z,.cons step tail,by simp only [List.map_cons,obs,views],last⟩

private theorem Policy.Related.symm {P : Policy M} (h : P.Related r s) : P.Related s r := ⟨h.1.symm,h.2.symm⟩

private theorem Policy.terminal (P : Policy M) (same : P.Related r s) (wf : WF r)
    (stop : Terminal (RefStep P.oracle) r) : Terminal (RefStep P.oracle) s := by
  rintro v ⟨f,fire⟩
  obtain ⟨g,z,back,_⟩ := P.replay_step same.symm wf fire
  exact stop z ⟨g,back⟩

theorem Policy.halts_iff (P : Policy M) (same : P.Related r s) (wr : WF r) (ws : WF s) :
    Halts P.oracle r ↔ Halts P.oracle s := by
  suffices forward : ∀ {r s}, P.Related r s → WF r → WF s → Halts P.oracle r → Halts P.oracle s from
    ⟨forward same wr ws,forward same.symm ws wr⟩
  rintro r s rel wf wf' ⟨k,u,run,stop⟩
  obtain ⟨fs,path,_⟩ := run.labels
  obtain ⟨gs,v,tail,_,last⟩ := P.replay rel wf' path
  exact ⟨_,v,tail.steps,P.terminal last (FixedReference.wellFormed_trace wf path) stop⟩

private theorem closed_id (ct : t.Closed) : (source (.var 0) t).Closed := ⟨Nat.zero_lt_succ _,ct⟩

/-- Identify the specific state with the two forced events still in its
    history. The equality concerns the whole graph, including sharing nodes. -/
theorem identity_graph (ct : t.Closed) :
    graphOf (afterBeta (.var 0) t).net = graphOf (compileRoot allLAPP t) := by
  let o := FixedReference.oracle false
  have closed := closed_id ct
  obtain ⟨f,v,e,u,names,first,second,_,_,_,_,_,_,geometry⟩ :=
    PortOrigin.IdentityOperandReduction.frozen_names o allLAPP ct rfl
  obtain ⟨one,two⟩ := FrozenHeadSchedule.reference o closed
  obtain ⟨_,rfl⟩ := (one _ _).mp first
  obtain ⟨_,rfl⟩ := (two _ _).mp second
  exact (PortOrigin.IdentityOperandReduction.graph_of_forward names
    (compileRoot_wellFormed allLAPP t ct)
    (FixedReference.wellFormed (FixedReference.wellFormed (compileRoot_wellFormed allLAPP _ closed) first) second)
    geometry.nodes geometry.wires).symm

theorem identity_related (P : Policy M) (ct : t.Closed)
    (restored : P.memory (afterBeta (.var 0) t).past = P.start) :
    P.Related (refInit allLAPP t) (afterBeta (.var 0) t) :=
  ⟨(identity_graph ct).symm,restored.symm⟩

/-- Exact residual transfer at I t for a policy that gives the same memory
    after these particular two frames. No condition on later fan answers is
    imposed. Either side of the equivalence may lack a whole-net halt. -/
theorem identity_halts (P : Policy M) (ct : t.Closed)
    (restored : P.memory (afterBeta (.var 0) t).past = P.start) :
    (Halts P.oracle (afterBeta (.var 0) t) ↔ Halts P.oracle (refInit allLAPP t)) ∧
    (Halts P.oracle (initial (.var 0) t) ↔ Halts P.oracle (refInit allLAPP t)) := by
  have closed := closed_id ct
  have wf := reference_compiled_wellFormed closed (FrozenHeadBeta.trace P.oracle closed).1.steps
  have suffix := (P.halts_iff (identity_related P ct restored) (compileRoot_wellFormed allLAPP _ ct) wf).symm
  exact ⟨suffix,(FrozenHeadSchedule.root_halts_iff closed).trans suffix⟩

/-- A concrete class may inspect the whole current graph with the two
    participants distinguished and every previous fan meeting with its actual
    choice. The list is ordered from most to least recent. -/
def fanPolicy (choose : List (SiteGraph × Bool) → SiteGraph → Bool) : Policy (List (SiteGraph × Bool)) where
  start := []
  update past event := match event.2.pairing with
    | none => past
    | some bit => (event.1,bit) :: past
  answer := choose

theorem fan_identity_halts (choose : List (SiteGraph × Bool) → SiteGraph → Bool) (ct : t.Closed) :
    Halts (fanPolicy choose).oracle (initial (.var 0) t) ↔ Halts (fanPolicy choose).oracle (refInit allLAPP t) :=
  (identity_halts (fanPolicy choose) ct rfl).2

/-- Terminal witnesses retain every marked interaction in execution order and
    the entire final graph. In particular the length is the native step count. -/
def Finished (o : Oracle) (r : RefState) (events : List (SiteGraph × Action)) (z : Graph Tag) : Prop :=
  ∃ fs u, Trace (RefFire o) fs r u ∧ Terminal (RefStep o) u ∧ fs.map observation = events ∧ graphOf u.net = z

theorem Policy.finished_iff (P : Policy M) (same : P.Related r s) (wr : WF r) (ws : WF s) :
    Finished P.oracle r es z ↔ Finished P.oracle s es z := by
  suffices forward : ∀ {r s}, P.Related r s → WF r → WF s → Finished P.oracle r es z → Finished P.oracle s es z from
    ⟨forward same wr ws,forward same.symm ws wr⟩
  rintro r s rel wf wf' ⟨fs,u,run,stop,rfl,rfl⟩
  obtain ⟨gs,v,tail,views,last⟩ := P.replay rel wf' run
  exact ⟨gs,v,tail,P.terminal last (FixedReference.wellFormed_trace wf run) stop,views,last.1.symm⟩

/-- The two forced wrapper frames are exactly the extra native work, also
    when the remainder includes arbitrarily many fan choices. -/
theorem identity_finished (P : Policy M) (ct : t.Closed)
    (restored : P.memory (afterBeta (.var 0) t).past = P.start) :
    Finished P.oracle (initial (.var 0) t) es z ↔ ∃ tail,
      es = observation (rotationEvent (.var 0) t) :: observation (betaEvent (.var 0) t) :: tail ∧
      Finished P.oracle (refInit allLAPP t) tail z := by
  have closed := closed_id ct
  have wf := reference_compiled_wellFormed closed (FrozenHeadBeta.trace P.oracle closed).1.steps
  have transfer := fun tail => P.finished_iff (es := tail) (z := z) (identity_related P ct restored)
    (compileRoot_wellFormed allLAPP _ ct) wf
  obtain ⟨one,two⟩ := FrozenHeadSchedule.reference P.oracle closed
  constructor
  · rintro ⟨fs,u,run,stop,rfl,rfl⟩
    rcases (one.trace two).mp run with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨gs,rfl,rest⟩
    · exact (stop _ ⟨_,(one _ _).mpr ⟨rfl,rfl⟩⟩).elim
    · exact (stop _ ⟨_,(two _ _).mpr ⟨rfl,rfl⟩⟩).elim
    · exact ⟨_,rfl,(transfer _).mpr ⟨gs,_,rest,stop,rfl,rfl⟩⟩
  · rintro ⟨tail,rfl,bare⟩
    obtain ⟨gs,u,rest,stop,rfl,rfl⟩ := (transfer _).mp bare
    exact ⟨_,u,.cons ((one _ _).mpr ⟨rfl,rfl⟩) (.cons ((two _ _).mpr ⟨rfl,rfl⟩) rest),stop,rfl,rfl⟩

/-- No restriction on the two raw oracles, their names, or their histories,
    if every event in the particular supplied suffix is ordinary. -/
theorem fan_free_replay (same : graphOf r.net = graphOf s.net) (ws : WF s)
    (run : Trace (RefFire o) fs r u) (ordinary : ∀ f ∈ fs, f.action.pairing = none) (other : Oracle) :
    ∃ gs v, Trace (RefFire other) gs s v ∧ gs.map observation = fs.map observation ∧ graphOf u.net = graphOf v.net := by
  let P : Policy Unit := ⟨(),fun _ _ => (),fun _ _ => false⟩
  obtain ⟨gs,v,tail,events,last⟩ := P.replay ⟨same,Subsingleton.elim ..⟩ ws (FixedReference.switch_trace run ordinary P.oracle)
  have plain (g) (mem : g ∈ gs) : g.action.pairing = none := by
    obtain ⟨f,atF,eq⟩ := List.mem_map.mp (events ▸ List.mem_map_of_mem (f := observation) mem)
    exact (congrArg (fun e : SiteGraph × Action => e.2.pairing) eq) ▸ ordinary f atF
  exact ⟨gs,v,FixedReference.switch_trace tail plain other,events,last.1⟩

theorem identity_plain_halt (ct : t.Closed) (other : Oracle)
    (run : Trace (RefFire o) fs (refInit allLAPP t) u)
    (plain : ∀ f ∈ fs, f.action.pairing = none) (stop : Terminal (RefStep o) u) :
    Finished other (afterBeta (.var 0) t) (fs.map observation) (graphOf u.net) := by
  have closed := closed_id ct
  have wf := reference_compiled_wellFormed closed (FrozenHeadBeta.trace other closed).1.steps
  obtain ⟨gs,v,tail,events,graph⟩ := fan_free_replay (r := refInit allLAPP t) (s := afterBeta (.var 0) t)
    (identity_graph ct).symm wf run plain other
  have endU := reference_compiled_wellFormed ct run.steps
  have endV := FixedReference.wellFormed_trace wf tail
  have ends : FixedReference.state u endU = FixedReference.state v endV := Subtype.ext graph
  have fixed := (FixedReference.terminal_iff endU false).mpr ((ref_terminal_iff ..).mpr ((ref_terminal_iff ..).mp stop))
  rw [ends] at fixed
  have halt := (FixedReference.terminal_iff endV false).mp fixed
  exact ⟨gs,v,tail,(ref_terminal_iff ..).mpr ((ref_terminal_iff ..).mp halt),events,graph.symm⟩

/-- Replay an entire infinite sequence with aligned observations at every
    index. The same run realizes all finite prefixes. -/
theorem Policy.replay_infinite (P : Policy M) {states : Nat → RefState} {fs : Nat → Frame}
    (same : P.Related (states 0) s) (ws : WF s)
    (run : ∀ i, RefFire P.oracle (states i) (fs i) (states (i+1))) :
    ∃ (other : Nat → RefState) (gs : Nat → Frame), other 0 = s ∧
      ∀ i, RefFire P.oracle (other i) (gs i) (other (i+1)) ∧
        observation (gs i) = observation (fs i) ∧ P.Related (states i) (other i) := by
  classical
  let Fiber (i : Nat) := { v : RefState // P.Related (states i) v ∧ WF v }
  have lift (i) (v : Fiber i) : ∃ x : Frame × Fiber (i+1),
      RefFire P.oracle v.val x.1 x.2.val ∧ observation x.1 = observation (fs i) := by
    obtain ⟨g,u,step,eq,next⟩ := P.replay_step v.property.1 v.property.2 (run i)
    exact ⟨⟨g,⟨u,next,FixedReference.wellFormed v.property.2 step⟩⟩,step,eq⟩
  let seq : (i : Nat) → Fiber i := Nat.rec ⟨s,same,ws⟩ (fun i v => (lift i v).choose.2)
  exact ⟨fun i => (seq i).val,fun i => (lift i (seq i)).choose.1,rfl,fun i =>
    ⟨(lift i (seq i)).choose_spec.1,(lift i (seq i)).choose_spec.2,(seq i).property.1⟩⟩

private theorem Policy.infinite (P : Policy M) (same : P.Related r s) (ws : WF s)
    (run : Schedule.InfiniteRun (RefStep P.oracle) r) : Schedule.InfiniteRun (RefStep P.oracle) s := by
  obtain ⟨states,rfl,edges⟩ := run
  let fs (i : Nat) := (edges i).choose
  have steps (i : Nat) : RefFire P.oracle (states i) (fs i) (states (i+1)) := (edges i).choose_spec
  obtain ⟨other,gs,start,trace⟩ := P.replay_infinite same ws steps
  exact ⟨other,start,fun i => ⟨gs i,(trace i).1⟩⟩

/-- Both the finite terminal observations above and divergence transfer
    between the compiled operand and the frozen identity application. -/
theorem identity_infinite (P : Policy M) (ct : t.Closed)
    (restored : P.memory (afterBeta (.var 0) t).past = P.start) :
    Schedule.InfiniteRun (RefStep P.oracle) (initial (.var 0) t) ↔
      Schedule.InfiniteRun (RefStep P.oracle) (refInit allLAPP t) := by
  have closed := closed_id ct
  have wf := reference_compiled_wellFormed closed (FrozenHeadBeta.trace P.oracle closed).1.steps
  have same := identity_related P ct restored
  obtain ⟨one,two⟩ := FrozenHeadSchedule.reference P.oracle closed
  constructor
  · intro run
    obtain ⟨rest,eq,tail⟩ := (one.maximal two).mp (.infinite run)
    cases tail with
    | finite => cases eq
    | infinite path => exact P.infinite same.symm (compileRoot_wellFormed allLAPP _ ct) path
  · intro run
    have inf := P.infinite same wf run
    have whole := (one.maximal two).mpr (show ∃ rest, none = _ ∧ _ from ⟨none,rfl,.infinite inf⟩)
    cases whole with | infinite path => exact path

/-- An unrestricted history oracle can distinguish the residual from the
    fresh compilation at an actual fan. This counterexample concerns trace
    transport and makes no claim that their halting behavior differs. -/
def countSeven : Oracle := fun r _ _ => r.past.length == 7

def annAfterSeven (s : RefState) : Prop := ∃ fs u f v,
  Trace (RefFire countSeven) fs s u ∧ fs.length = 7 ∧ RefFire countSeven u f v ∧ f.action.pairing = some true

theorem history_counterexample :
    annAfterSeven (refInit allLAPP ReferenceExamples.omega) ∧
      ¬ annAfterSeven (afterBeta (.var 0) ReferenceExamples.omega) := by
  let s := refInit allLAPP ReferenceExamples.omega
  let u := Nat.repeat (ReferenceDriver.tick countSeven) 7 s
  have size : u.past.length = 7 := by decide +kernel
  constructor
  · obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix countSeven 7 s
    obtain ⟨fs,path,_⟩ := pre.labels
    change Trace (RefFire countSeven) fs s u at path
    have logs := congrArg List.length (FixedReference.past_of_trace path)
    have size' : fs.length = 7 := by simpa [s,refInit,size] using logs.symm
    have active : ActiveAt nativeSignature u.net 14 7 .dupPos .dupNeg := by
      apply (PortOrigin.First.mem_moves u.net ⟨14,7,.dupPos,.dupNeg⟩).mp
      decide +kernel
    obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (countSeven u 14 7))
    exact ⟨fs,u,_,_,path,size',RefFire.fire active rule,by simp [frameOf,actionOf,countSeven,size]⟩
  · rintro ⟨fs,v,f,w,path,len,edge,ann⟩
    have logs := congrArg List.length (FixedReference.past_of_trace path)
    have size' : v.past.length = 9 := by simpa [len,afterBeta] using logs
    cases edge with
    | fire active chosen =>
      simp only [frameOf,actionOf,countSeven,size'] at ann
      split at ann <;> cases ann

end S8S10.FrozenResidualTransfer
