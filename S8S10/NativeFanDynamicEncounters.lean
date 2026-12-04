import S8S10.NativeFanDynamicResiduals
import S8S10.LampingAmbientFan
import Lamping.Lamping.CorridorTransport
import Lamping.Lamping.PathSitePrincipalRoutes

namespace S8S10.PortOrigin.NativeFanDynamicResiduals

open Lamping AG Graph

private def fanPair : Schema → Bool
  | .fanCancel _ | .fanAction .fan _ _ _ => true
  | _ => false

structure Encounter (N : Type) where
  schema : Schema
  active : N × List Birth
  passive : N × List Birth

variable {B : Type} [FiniteNames B] {g m h z : ActualNet B} {s : Schema} {ss ts : List Schema}

def SiteMap.localEncounter (p : SiteMap s g h) : Encounter g.Node :=
  ⟨s,(p.ends.1,[]),(p.ends.2,[])⟩

@[simp] private theorem local_schema (p : SiteMap s g h) : p.localEncounter.schema = s := rfl

private def SiteMap.pullSide (p : SiteMap s g h) (v : h.Node × List Birth) : g.Node × List Birth :=
  ((p.back v.1).1,(p.back v.1).2 :: v.2)

private def SiteMap.pull (p : SiteMap s g h) (e : Encounter h.Node) : Encounter g.Node :=
  ⟨e.schema,p.pullSide e.active,p.pullSide e.passive⟩

/-- Read all actual ANN and COMM steps, in chronological order. Both
participants are independently traced back to the same initial cut. -/
def Route.contacts {g h : ActualNet B} {ss} (r : Route g h ss) : List (Encounter g.Node) :=
  match r with
  | .iso _ => []
  | .cons p q =>
    let later := q.contacts.map p.pull
    if fanPair p.localEncounter.schema then p.localEncounter :: later else later

/-- The real before and after graphs of an occurrence, its finite physical
prefix and suffix, and both selected vertices in the carrier before rewriting. -/
def Fired (g h : ActualNet B) (ss : List Schema) (e : Encounter g.Node) : Prop :=
  ∃ (cut next : ActualNet B) (pre post : List Schema) (r : Route g cut pre) (step : SiteMap e.schema cut next),
    Nonempty (Route next h post) ∧ ss = pre ++ e.schema :: post ∧ fanPair e.schema = true ∧
    r.back step.ends.1 = e.active ∧ r.back step.ends.2 = e.passive

private theorem Fired.pull {e : Encounter m.Node} (p : SiteMap s g m) (occ : Fired m h ss e) :
    Fired g h (s :: ss) (p.pull e) := by
  obtain ⟨cut,next,pre,post,past,step,tail,script,tag,left,right⟩ := occ
  refine ⟨cut,next,s :: pre,post,.cons p past,step,tail,congrArg (s :: ·) script,tag,?_,?_⟩
  · change p.pullSide (past.back step.ends.1) = p.pullSide e.active
    rw [left]
  · change p.pullSide (past.back step.ends.2) = p.pullSide e.passive
    rw [right]

theorem Route.contact_fired (r : Route g h ss) (e : Encounter g.Node) (hit : e ∈ r.contacts) : Fired g h ss e := by
  induction r with
  | iso => simp [Route.contacts] at hit
  | @cons g m h s ss p q ih =>
    have later (mem : e ∈ q.contacts.map p.pull) : Fired g h (s :: ss) e := by
      obtain ⟨a,found,rfl⟩ := List.mem_map.mp mem
      exact (ih a found).pull p
    by_cases tag : fanPair s = true
    · rw [Route.contacts,local_schema,if_pos tag,List.mem_cons] at hit
      rcases hit with rfl | other
      · exact ⟨g,m,[],ss,.iso (.refl _),p,⟨q⟩,rfl,tag,rfl,rfl⟩
      · exact later other
    · rw [Route.contacts,local_schema,if_neg tag] at hit
      exact later hit

theorem Route.contacts_schema (r : Route g h ss) :
    r.contacts.map Encounter.schema = ss.filter fanPair := by
  induction r with
  | iso => rfl
  | @cons g m h s ss p q ih =>
    cases pick : fanPair s <;> simp [Route.contacts,pick,List.map_map] <;>
      first | exact congrArg (s :: ·) ih | exact ih

def Route.between (r : Route g h ss) [DecidableEq g.Node] (x y : g.Node) : List (Encounter g.Node) :=
  r.contacts.filter fun e => (e.active.1 == x && e.passive.1 == y) || (e.active.1 == y && e.passive.1 == x)

theorem Route.mem_between (r : Route g h ss) [DecidableEq g.Node] (x y : g.Node) {e} :
    e ∈ r.between x y ↔ e ∈ r.contacts ∧ (e.active.1 = x ∧ e.passive.1 = y ∨ e.active.1 = y ∧ e.passive.1 = x) := by
  simp [Route.between]

def Encounter.low (e : Encounter g.Node) : Nat := levels e.active.2 (g.net.label e.active.1).index
def Encounter.high (e : Encounter g.Node) : Nat := levels e.passive.2 (g.net.label e.passive.1).index

/-- Both index histories lead to the actual schema. The physical source fan
names can coincide when two different branches of one origin meet later. -/
theorem Fired.levels {e : Encounter g.Node} (fire : Fired g h ss e) :
    (g.net.label e.active.1).sort = .op .fan ∧ (g.net.label e.passive.1).sort = .op .fan ∧
      ((e.low (g := g) = e.high (g := g) ∧ e.schema = .fanCancel (e.low (g := g))) ∨
       ∃ lt : e.low (g := g) < e.high (g := g), e.schema = .fanAction .fan _ _ lt) := by
  obtain ⟨cut,next,pre,post,r,p,_,_,pair,ac,pa⟩ := fire
  have acIndex := (r.index_back p.ends.1).symm.trans (congrArg Graph.Label.index p.end_labels.1)
  have paIndex := (r.index_back p.ends.2).symm.trans (congrArg Graph.Label.index p.end_labels.2)
  have acSort := (r.sort_back p.ends.1).symm.trans (congrArg Graph.Label.sort p.end_labels.1)
  have paSort := (r.sort_back p.ends.2).symm.trans (congrArg Graph.Label.sort p.end_labels.2)
  rw [ac] at acIndex acSort
  rw [pa] at paIndex paSort
  change e.low (g := g) = e.schema.low at acIndex
  change e.high (g := g) = e.schema.high at paIndex
  rw [acIndex,paIndex,acSort,paSort]
  cases tag : e.schema with
  | beta | croCancel | braCancel | croAction | braAction => rw [tag] at pair; contradiction
  | fanCancel i => exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  | fanAction f i j lt =>
    rw [tag] at pair
    cases f <;> first | contradiction | exact ⟨rfl,rfl,.inr ⟨lt,rfl⟩⟩

private theorem later_contact (p : SiteMap s g m) (q : Route m h ss) {e}
    (hit : e ∈ q.contacts) : p.pull e ∈ (Route.cons p q).contacts := by
  have mem := List.mem_map_of_mem (f := p.pull) hit
  by_cases pick : fanPair s = true
  · simpa only [Route.contacts,SiteMap.localEncounter,if_pos pick] using List.mem_cons_of_mem p.localEncounter mem
  · simpa only [Route.contacts,SiteMap.localEncounter,if_neg pick] using mem

/-- If all copies of a source disappear, some recorded ANN actually has that
source as an endpoint. Its other endpoint is recovered independently. -/
theorem Route.extinction_encounter (r : Route g h ss) {x : g.Node} (dead : r.extinct x) :
    ∃ e ∈ r.contacts, (∃ i, e.schema = .fanCancel i) ∧ (e.active.1 = x ∨ e.passive.1 = x) := by
  induction r with
  | iso => contradiction
  | @cons g m h s ss p q ih =>
    rcases dead with killed | ⟨⟨v,back⟩,all⟩
    · obtain ⟨i,rfl⟩ := p.cancel_schema killed
      refine ⟨p.localEncounter,by simp [Route.contacts,fanPair],⟨i,rfl⟩,?_⟩
      exact (p.cancels_end killed).elim (fun u => .inl u.symm) (fun u => .inr u.symm)
    · obtain ⟨e,seen,schema,side⟩ := ih (all v back)
      refine ⟨p.pull e,later_contact p q seen,schema,?_⟩
      exact side.elim (fun hit => .inl ((congrArg (fun n => (p.back n).1) hit).trans back))
        (fun hit => .inr ((congrArg (fun n => (p.back n).1) hit).trans back))

private theorem principal_role {i j : Op} (eq : i = j) :
    HEq (Sum.inl () : Port (.op i)) (Sum.inl () : Port (.op j)) := by cases eq; rfl

private theorem principal_cast {k : Kind} (eq : k = .op .fan) :
    HEq (eq.symm ▸ Sum.inl () : Port k) (Sum.inl () : Port (.op .fan)) := by cases eq; rfl

/-- Extract the actual subdivided principal path from the connected
component of the fired rewrite. The site is constructed from the step. -/
theorem SiteMap.principal (p : SiteMap s g h) :
    ∃ c : TransparentCorridor g.net, c.first.1 = p.ends.1 ∧ c.last.1 = p.ends.2 ∧
      HEq c.first.2 (Sum.inl () : Port (.op s.active)) ∧
      HEq c.last.2 (Sum.inl () : Port (.op s.passive)) := by
  cases p with
  | atSite k site before after =>
    obtain ⟨es,first,last,transparency⟩ := site.principal_route
    let route : TransparentCorridor site.net :=
      ⟨⟨.inr (.inl ()),.inl ()⟩,⟨.inr (.inr ()),.inl ()⟩,es,first,last,transparency⟩
    exact ⟨route.map before.symm,before.symm.port_node _,before.symm.port_node _,
      before.symm.port_role route.first,before.symm.port_role route.last⟩

theorem SiteMap.fan_site (p : SiteMap s g h) (active : s.active = .fan) (passive : s.passive = .fan) :
    ∃ pair : LampingRootFanSite.Site g.net, pair.left.val = p.ends.1 ∧ pair.right.val = p.ends.2 := by
  obtain ⟨c,ac,pa,acRole,paRole⟩ := p.principal
  let l : LampingRootFanSite.Fan g.net := ⟨p.ends.1,(congrArg Graph.Label.sort p.end_labels.1).trans (congrArg Kind.op active)⟩
  let r : LampingRootFanSite.Fan g.net := ⟨p.ends.2,(congrArg Graph.Label.sort p.end_labels.2).trans (congrArg Kind.op passive)⟩
  refine ⟨⟨l,r,c,?_,?_⟩,rfl,rfl⟩
  · exact congrArg Sum.inl (Sigma.ext ac ((acRole.trans (principal_role active)).trans (principal_cast l.property).symm))
  · exact congrArg Sum.inl (Sigma.ext pa ((paRole.trans (principal_role passive)).trans (principal_cast r.property).symm))

private theorem segments_iff (pair : LampingRootFanSite.Site g.net) (x y : Bool) (a b : Context) :
    Labelling g.net (pair.segments x y) a b ↔
      LampingFanRoutes.Route (g.net.label pair.left.val).index (g.net.label pair.right.val).index x y a b := by
  constructor
  · intro lab
    obtain ⟨c,d,l,route,r⟩ := pair.split x y [] [] (by simpa using lab)
    cases l
    cases r
    exact route
  · intro route
    have around : LampingAmbientFan.outside pair [] [] a b x y a b := ⟨.single _ _,.single _ _⟩
    simpa only [List.nil_append,List.append_nil] using LampingAmbientFan.plug pair around route

/-- Both dynamic backtraces determine the indexed traversal at each of
the four actual auxiliary pairs on the input of the recorded graph step. -/
theorem Fired.passages {e : Encounter g.Node} (fire : Fired g h ss e) :
    ∃ (cut next : ActualNet B) (pre post : List Schema) (past : Route g cut pre),
      GraphStep e.schema cut next ∧ GraphTrace next h post ∧ ss = pre ++ e.schema :: post ∧
      ∃ pair : LampingRootFanSite.Site cut.net, past.back pair.left.val = e.active ∧ past.back pair.right.val = e.passive ∧
        (∀ x y a b, Labelling cut.net (pair.segments x y) a b ↔
          InitialOffsets.fanAt (e.low (g := g)) x a = InitialOffsets.fanAt (e.high (g := g)) y b) ∧
        ∀ x y, Patch.supports (decide (e.low (g := g) = e.high (g := g))) x y = true ↔
          ∃ a b, Labelling cut.net (pair.segments x y) a b := by
  obtain ⟨_,_,decision⟩ := fire.levels
  obtain ⟨cut,next,pre,post,r,p,⟨later⟩,script,_,ac,pa⟩ := fire
  have ops : e.schema.active = .fan ∧ e.schema.passive = .fan := by
    rcases decision with ⟨_,tag⟩ | ⟨_,tag⟩ <;> rw [tag] <;> exact ⟨rfl,rfl⟩
  obtain ⟨pair,left,right⟩ := p.fan_site ops.1 ops.2
  have lhs : r.back pair.left.val = e.active := left ▸ ac
  have rhs : r.back pair.right.val = e.passive := right ▸ pa
  have lo := r.index_back pair.left.val
  have hi := r.index_back pair.right.val
  rw [lhs] at lo
  rw [rhs] at hi
  refine ⟨cut,next,pre,post,r,p.graphStep,later.graphTrace,script,pair,lhs,rhs,?_,?_⟩
  · intro x y a b
    simpa only [lo,hi,Encounter.low,Encounter.high] using (segments_iff pair x y a b).trans (LampingFanRoutes.route_iff ..)
  · intro x y
    rw [LampingFanRoutes.native_support]
    apply exists_congr
    intro a
    apply exists_congr
    intro b
    simpa only [lo,hi,Encounter.low,Encounter.high] using (segments_iff pair x y a b).symm

open LampingReferenceFactor (input GraphFor)
open Compiler.CompiledForks (Origin)
open Source (Addr)

/-- Read a sharing address directly off the nested carrier of the AG
compiler. The two free-index proofs come from its actual shared-variable node. -/
structure Printed (n : Nat) (t : Lambda.Term) (lab : Graph.Label AG.signature) where
  path : Lambda.Path
  index : Nat
  fn : Lambda.Term
  arg : Lambda.Term
  application : Lambda.subtermAt t path = some (.app fn arg)
  freeFunction : AG.free fn index
  freeArgument : AG.free arg index
  level : lab = AG.label .fan (n + path.count .arg)

private def Printed.body (x : Printed n t lab) : Printed n (.lam t) lab :=
  ⟨.body :: x.path,x.index,x.fn,x.arg,x.application,x.freeFunction,x.freeArgument,by simpa using x.level⟩

private def Printed.function (x : Printed n t lab) (a : Lambda.Term) : Printed n (.app t a) lab :=
  ⟨.fn :: x.path,x.index,x.fn,x.arg,x.application,x.freeFunction,x.freeArgument,by simpa using x.level⟩

private def Printed.argument (f : Lambda.Term) (x : Printed (n+1) t lab) : Printed n (.app f t) lab :=
  ⟨.arg :: x.path,x.index,x.fn,x.arg,x.application,x.freeFunction,x.freeArgument,
    by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using x.level⟩

def locate : (t : Lambda.Term) → (n : Nat) → (v : (AG.encode n t).N) → ((AG.encode n t).net.label v).sort = .op .fan →
    Printed n t ((AG.encode n t).net.label v)
  | .var _, _, _, kind => nomatch kind
  | .lam b, n, v, kind => by
    revert kind v
    dsimp only [AG.encode]
    by_cases h : AG.free b 0
    · rw [dif_pos h]
      rintro (old | x) k
      · exact nomatch k
      · exact (locate b n x k).body
    · rw [dif_neg h]
      rintro ((old | garbage) | x) k
      · exact nomatch k
      · exact nomatch k
      · exact (locate b n x k).body
  | .app f a, n, v, kind => by
    rcases v with (app | bra | shared) | (v | v)
    · exact nomatch kind
    · exact nomatch kind
    · exact ⟨[],shared.val.val,f,a,rfl,shared.property,shared.val.property,by simp; rfl⟩
    · exact (locate f n v kind).function a
    · exact (locate a (n+1) v kind).argument f


/-- Independently read the source syntax of both participants of every
recorded crossing. The recovered sharing sites need not coincide. -/
def RoutedRoots {t : Term} (e : Encounter (LampingReferenceFactor.initial t).Node) :=
  Printed 0 (input t) ((LampingReferenceFactor.initial t).net.label e.active.1) ×
  Printed 0 (input t) ((LampingReferenceFactor.initial t).net.label e.passive.1)

def Fired.roots {t : Term} {g : GraphFor t} {e} (fire : Fired (LampingReferenceFactor.initial t) g ss e) :
    RoutedRoots e :=
  (locate (input t) 0 e.active.1 fire.levels.1,locate (input t) 0 e.passive.1 fire.levels.2.1)

theorem Fired.root_levels {t : Term} {g : GraphFor t} {e} (fire : Fired (LampingReferenceFactor.initial t) g ss e) :
    e.low (g := LampingReferenceFactor.initial t) = NativeFanDynamicResiduals.levels e.active.2 (fire.roots.1.path.count .arg) ∧
    e.high (g := LampingReferenceFactor.initial t) = NativeFanDynamicResiduals.levels e.passive.2 (fire.roots.2.path.count .arg) := by
  simp only [Encounter.low,Encounter.high,fire.roots.1.level,fire.roots.2.level,AG.label,Nat.zero_add]
  trivial

/-- Observe a compiler-selected sharing address on any finite classical
run. If it has disappeared, return an actual fired ANN with both input
histories and the independently recovered second source fan. -/
theorem AtCut.account {t : Term} {g : GraphFor t} {r : Route (LampingReferenceFactor.initial t) g ss}
    {d : Origin} {u w : Addr} (known : AtCut r d u w) :
    ∃ x, NativeFanOriginAddress.fanAt 0 (input t) (NativeFanOriginAddress.site d u w)
        (NativeFanOriginAddress.index u w) = some x ∧
      ((∃ v bs, r.back v = (x,bs) ∧ g.net.label v =
        AG.label .fan (levels bs ((NativeFanOriginAddress.site d u w).count .arg))) ∨
       (r.extinct x ∧ ∃ e ∈ r.contacts, (∃ i, e.schema = .fanCancel i) ∧
         (e.active.1 = x ∨ e.passive.1 = x) ∧ Fired (LampingReferenceFactor.initial t) g ss e)) := by
  classical
  obtain ⟨x,found,members,empty,_⟩ := known
  refine ⟨x,found,?_⟩
  by_cases vanished : r.fiber x = []
  · have gone := empty.mp vanished
    obtain ⟨e,hit,tag,side⟩ := r.extinction_encounter gone
    exact .inr ⟨gone,e,hit,tag,side,r.contact_fired _ hit⟩
  · obtain ⟨⟨v,bs⟩,hit⟩ := List.exists_mem_of_ne_nil _ vanished
    exact .inl ⟨v,bs,((members v bs).1).mp hit,(members v bs).2 hit⟩

private def nodeEquality : (t : Lambda.Term) → (n : Nat) → DecidableEq (AG.encode n t).N
  | .var _,_ => inferInstanceAs (DecidableEq Unit)
  | .lam b,n => by
    letI := nodeEquality b n
    dsimp only [AG.encode]
    split <;> infer_instance
  | .app f a,n => by
    letI := nodeEquality f n
    letI := nodeEquality a (n+1)
    change DecidableEq (AG.AppNodes f a ⊕ ((AG.encode n f).N ⊕ (AG.encode (n+1) a).N))
    infer_instance

/-- The native request itself stores all three absolute source positions.
Read its AG fan before looking at any graph reduction. -/
def seedAt (t : Term) (q : SourceForkRequests.Request) (l v : Addr) : Option (LampingReferenceFactor.initial t).Node :=
  let u := l.drop (q.owner.length+1)
  let w := v.drop (q.owner.length+1)
  let part := NativeFanOriginAddress.common (u.map LampingProjection.direction) (w.map LampingProjection.direction)
  NativeFanOriginAddress.fanAt 0 (input t) (q.owner.map LampingProjection.direction ++ .body :: part)
    (NativeFanOriginAddress.index u w)

def seeds (t : Term) (tree : BilateralPortAncestry.Origin) : List (LampingReferenceFactor.initial t).Node :=
  tree.leaves.flatMap fun q => q.left.flatMap fun l => q.right.filterMap (seedAt t q l)

theorem mem_seeds (t : Term) (tree : BilateralPortAncestry.Origin) (x : (LampingReferenceFactor.initial t).Node) :
    x ∈ seeds t tree ↔ ∃ q ∈ tree.leaves, ∃ l ∈ q.left, ∃ v ∈ q.right, seedAt t q l v = some x := by
  simp [seeds]

def Route.forTrees {t : Term} {g : GraphFor t} (r : Route (LampingReferenceFactor.initial t) g ss)
    (x y : BilateralPortAncestry.Origin) : List (Encounter (LampingReferenceFactor.initial t).Node) :=
  letI : DecidableEq (LampingReferenceFactor.initial t).Node := nodeEquality (input t) 0
  let left := seeds t x
  let right := seeds t y
  r.contacts.filter fun e => (left.contains e.active.1 && right.contains e.passive.1) ||
    (left.contains e.passive.1 && right.contains e.active.1)

theorem Route.mem_forTrees {t : Term} {g : GraphFor t} (r : Route (LampingReferenceFactor.initial t) g ss)
    (x y : BilateralPortAncestry.Origin) {e} : e ∈ r.forTrees x y ↔ e ∈ r.contacts ∧
      (e.active.1 ∈ seeds t x ∧ e.passive.1 ∈ seeds t y ∨ e.passive.1 ∈ seeds t x ∧ e.active.1 ∈ seeds t y) := by
  letI : DecidableEq (LampingReferenceFactor.initial t).Node := nodeEquality (input t) 0
  simp [Route.forTrees]

/-- Exhaustive finite comparison of a native contact's two producer
histories with the ANN/COMM sites of a supplied registered AG history.
All input identifiers come from the two saved states and physical rewrites. -/
def Route.compare {t : Term} {g : GraphFor t} (r : Route (LampingReferenceFactor.initial t) g ss)
    (A : Placement) (raw : RefState) (p n : Nat) : Option (List (Encounter (LampingReferenceFactor.initial t).Node)) := do
  let x ← BilateralPortAncestry.origin (SourceForkRequests.lookup A t) raw.past p
  let y ← BilateralPortAncestry.origin (SourceForkRequests.lookup A t) raw.past n
  return r.forTrees x y

theorem compare_meeting {g : GraphFor t} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) raw)
    (live : HistoryOracle.LiveFan raw p n) (trace : GraphTrace (LampingReferenceFactor.initial t) g ss) :
    ∃ (r : Route (LampingReferenceFactor.initial t) g ss) (x y : BilateralPortAncestry.Origin)
      (hits : List (Encounter (LampingReferenceFactor.initial t).Node)),
      BilateralPortAncestry.origin (SourceForkRequests.lookup A t) raw.past p = some x ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup A t) raw.past n = some y ∧
      r.compare A raw p n = some hits ∧
      (∀ q ∈ x.leaves ++ y.leaves, ∀ l ∈ q.left, ∀ v ∈ q.right, ∃ z, seedAt t q l v = some z) ∧
      (∀ e, e ∈ hits ↔ e ∈ r.contacts ∧
        (e.active.1 ∈ seeds t x ∧ e.passive.1 ∈ seeds t y ∨ e.passive.1 ∈ seeds t x ∧ e.active.1 ∈ seeds t y)) ∧
      ∀ e ∈ hits, Fired (LampingReferenceFactor.initial t) g ss e := by
  obtain ⟨r,x,y,hx,hy,all⟩ := meeting_cuts ct pre live trace
  refine ⟨r,x,y,r.forTrees x y,hx,hy,by simp [Route.compare,hx,hy],?_,
    fun _ => r.mem_forTrees x y,fun e h => r.contact_fired e ((r.mem_forTrees x y).mp h).1⟩
  intro q hit l left v right
  obtain ⟨id,d,_,_,owner,uses⟩ := all q hit
  obtain ⟨u,_,w,_,rfl,rfl,atCut⟩ := uses l left v right
  obtain ⟨z,found,_⟩ := atCut
  refine ⟨z,?_⟩
  have strip (ownerPath rest : Addr) : (ownerPath ++ .body :: rest).drop (ownerPath.length+1) = rest := by
    induction ownerPath with | nil => rfl | cons a tail ih => exact ih
  simpa only [seedAt,owner,strip,NativeFanOriginAddress.site] using found

/-- Check whether this native producer's saved use pairs include every
original fan of the AG input graph, by enumerating that input carrier. -/
def covers (t : Term) (tree : BilateralPortAncestry.Origin) : Bool :=
  letI : DecidableEq (LampingReferenceFactor.initial t).Node := nodeEquality (input t) 0
  let names := seeds t tree
  FiniteNames.all.all fun v => decide (((LampingReferenceFactor.initial t).net.label v).sort ≠ .op .fan) || names.contains v

theorem covers_iff (t : Term) (tree : BilateralPortAncestry.Origin) : covers t tree = true ↔
    ∀ v, ((LampingReferenceFactor.initial t).net.label v).sort = .op .fan → v ∈ seeds t tree := by
  letI : DecidableEq (LampingReferenceFactor.initial t).Node := nodeEquality (input t) 0
  simp only [covers,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  constructor
  · intro all v fan
    exact (all v (FiniteNames.complete v)).resolve_left (fun no => no fan)
  · intro all v _
    by_cases kind : ((LampingReferenceFactor.initial t).net.label v).sort = .op .fan
    · exact .inr (all v kind)
    · exact .inl kind

/-- A positive comparison forced from input coverage and loss at the
terminal carrier. There are no restrictions on intervening graph schemas. -/
theorem Route.forced_ANN {t : Term} {g : GraphFor t} (r : Route (LampingReferenceFactor.initial t) g ss)
    (x y : BilateralPortAncestry.Origin) (z : (LampingReferenceFactor.initial t).Node)
    (old : z ∈ seeds t x) (fan : ((LampingReferenceFactor.initial t).net.label z).sort = .op .fan)
    (other : covers t y = true) (terminal : ∀ v : g.Node, (r.back v).1 ≠ z) :
    ∃ e ∈ r.forTrees x y, (∃ i, e.schema = .fanCancel i) ∧
      (e.active.1 = z ∨ e.passive.1 = z) ∧ Fired (LampingReferenceFactor.initial t) g ss e := by
  have dead := (r.extinct_iff z fan).mpr (fun ⟨v,eq⟩ => terminal v eq)
  obtain ⟨e,hit,tag,side⟩ := r.extinction_encounter dead
  have actual := r.contact_fired e hit
  have all := (covers_iff t y).mp other
  refine ⟨e,(r.mem_forTrees x y).mpr ⟨hit,?_⟩,tag,side,actual⟩
  rcases side with ac | pa
  · exact .inl ⟨ac ▸ old,all _ actual.levels.2.1⟩
  · exact .inr ⟨pa ▸ old,all _ actual.levels.1⟩

/-- Every previously observed contact retains its order, names, and copy
words when more rewrites are appended to this physical history. -/
theorem Route.contacts_prefix (r : Route g m ss) (later : Route m h ts) :
    r.contacts <+: (r.append later).contacts := by
  induction r with
  | iso => exact List.nil_prefix
  | @cons g mid m s ss p q ih =>
    obtain ⟨more,hmore⟩ := ih later
    refine ⟨more.map p.pull,?_⟩
    change (Route.cons p q).contacts ++ _ = (Route.cons p (q.append later)).contacts
    rw [Route.contacts,Route.contacts,← hmore,List.map_append]
    split <;> rfl

theorem Route.forTrees_prefix {t : Term} {g m : GraphFor t} (r : Route (LampingReferenceFactor.initial t) g ss)
    (later : Route g m ts) (x y : BilateralPortAncestry.Origin) :
    r.forTrees x y <+: (r.append later).forTrees x y := by
  obtain ⟨more,hmore⟩ := r.contacts_prefix later
  unfold Route.forTrees
  rw [← hmore,List.filter_append]
  exact ⟨_,rfl⟩

/-- Seeing a passive fan-copy branch in a final fan's physical word
forces an actual COMM in the earlier graph. Its second source is computed
from the other vertex of the same fired site. -/
theorem Route.copy_encounter (r : Route g h ss) (v : h.Node) (kind : (h.net.label v).sort = .op .fan)
    (seen : Birth.fanPassive branch ∈ (r.back v).2) :
    ∃ e ∈ r.contacts, (∃ i j, ∃ lt : i < j, e.schema = .fanAction .fan i j lt) ∧ e.passive.1 = (r.back v).1 := by
  induction r with
  | iso => cases seen
  | @cons g m h s ss p q ih =>
    rcases List.mem_cons.mp seen with first | rest
    · obtain ⟨⟨i,j,lt,rfl⟩,old⟩ := p.passive_fan _ first.symm ((q.sort_back v).symm.trans kind)
      exact ⟨p.localEncounter,by simp [Route.contacts,fanPair],⟨i,j,lt,rfl⟩,old.symm⟩
    · obtain ⟨e,hit,tag,old⟩ := ih v kind rest
      exact ⟨p.pull e,later_contact p q hit,tag,congrArg (fun n => (p.back n).1) old⟩

theorem Route.forced_COMM {t : Term} {g : GraphFor t} (r : Route (LampingReferenceFactor.initial t) g ss)
    (x y : BilateralPortAncestry.Origin) (v : g.Node) (kind : (g.net.label v).sort = .op .fan)
    (old : (r.back v).1 ∈ seeds t x) (other : covers t y = true) (copy : Birth.fanPassive branch ∈ (r.back v).2) :
    ∃ e ∈ r.forTrees x y, (∃ i j, ∃ lt : i < j, e.schema = .fanAction .fan i j lt) ∧
      e.passive.1 = (r.back v).1 ∧ Fired (LampingReferenceFactor.initial t) g ss e := by
  obtain ⟨e,hit,tag,side⟩ := r.copy_encounter v kind copy
  have actual := r.contact_fired e hit
  exact ⟨e,(r.mem_forTrees x y).mpr ⟨hit,.inr ⟨side ▸ old,(covers_iff t y).mp other _ actual.levels.1⟩⟩,tag,side,actual⟩

end S8S10.PortOrigin.NativeFanDynamicResiduals
