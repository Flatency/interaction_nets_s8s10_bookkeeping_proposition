import S8S10.GateOperandFront
import S8S10.GateOperandPlacements

namespace S8S10.PortOrigin.CopiedGateFront

open GroupedSelfLive (src)
open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open GroupedRequestOrigins (Request History)
open FrozenSocketOrigins (locate Origin)
open GroupedLambdaSockets (Sockets)
open Development (Mark)

abbrev lam (s : Nat) (p n : Tree) := Tree.output (actionOf .lam .dupNeg false) s p n
abbrev app (s : Nat) (p n : Tree) := Tree.output (actionOf .lapp .dupNeg false) s p n

structure Shape where
  side : Bool
  binder : Tree
  outer : Tree
  gate : Tree
  inner : Tree
  bodyApp : Tree
  deriving DecidableEq, Repr

def Shape.prior (s : Shape) : Key := (lam 2 s.binder s.outer,app 2 s.gate s.inner)
def Shape.body (s : Shape) := lam 3 s.binder s.outer
def Shape.mover (s : Shape) := app (if s.side then 2 else 3) s.bodyApp s.body
def Shape.copy (s : Shape) := app s.side.toNat s.gate s.inner
def Shape.operand (s : Shape) := app 2 s.copy s.mover
def Shape.key (s : Shape) : Key :=
  (.output (actionOf .dupPos .dupNeg false) (2+s.side.toNat) s.prior.1 s.prior.2,s.operand)

/-- Recover the shared parents, the sibling body front, and the chosen
    copy from native producer trees. No label is inferred from an address. -/
def shape (k : Key) : Option Shape := do
  let .output a slot (.output _ _ binder outer) (.output _ _ gate inner) := k.1 | none
  let .output _ _ _ (.output _ _ body _) := k.2 | none
  let side ← GroupedResidualPins.commPort a slot
  let s : Shape := ⟨side,binder,outer,gate,inner,body⟩
  guard (k == s.key)
  return s

theorem shape_iff : shape k = some s ↔ k = s.key := by
  constructor
  · intro hit
    unfold shape at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,guarded,last_⟩ := Option.bind_eq_some_iff.mp h
    cases last_
    unfold guard at guarded
    split at guarded <;> try contradiction
    exact beq_iff_eq.mp (by assumption)
  · rintro rfl
    cases s with | mk b p n q r body =>
      simp [Shape.key,Shape.operand,Shape.mover,Shape.prior,shape,GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩,guard]

private def appHistory (g : Net Tag) (tree : Tree) : Option History := do
  let .object (.node .lapp h) ← locate g tree | none
  return h

private theorem appHistory_iff : appHistory g tree = some h ↔ locate g tree = some (.object (.node .lapp h)) := by
  constructor
  · intro hit
    obtain ⟨_,found,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    cases rest
    exact found
  · intro hit
    simp [appHistory,hit]

structure Geometry where
  site : Shape
  prior : GateOperandFront.Geometry
  bodyApp : History
  deriving DecidableEq, Repr

def geometry (g : Net Tag) (k : Key) : Option Geometry := do
  let s ← shape k
  return ⟨s,← GateOperandFront.geometry g s.prior,← appHistory g s.bodyApp⟩

theorem geometry_iff : geometry g k = some d ↔ k = d.site.key ∧
    GateOperandFront.geometry g d.site.prior = some d.prior ∧ locate g d.site.bodyApp = some (.object (.node .lapp d.bodyApp)) := by
  constructor
  · intro hit
    obtain ⟨_,s,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,prior,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,body,last_⟩ := Option.bind_eq_some_iff.mp rest
    cases last_
    exact ⟨shape_iff.mp s,prior,appHistory_iff.mp body⟩
  · rintro ⟨id_,prior,body⟩
    simp [geometry,shape_iff.mpr id_,prior,appHistory_iff.mpr body]

def Geometry.copy (d : Geometry) := d.prior.inner.through d.site.side d.prior.gate
def Geometry.current (d : Geometry) : Sockets :=
  ⟨d.prior.tickets.positive,GroupedSocketBirth.axis d.prior.outer d.copy⟩
abbrev Data := Bool × Sockets × Sockets
def Geometry.data (d : Geometry) : Data := (d.site.side,d.prior.tickets,d.current)
def decode (g : Net Tag) (k : Key) : Option Data := (geometry g k).map Geometry.data

theorem decode_iff : decode g k = some value ↔ ∃ d, geometry g k = some d ∧ d.data = value :=
  Option.map_eq_some_iff

theorem silent (no : shape k = none) (g : Net Tag) : decode g k = none := by simp [decode,geometry,no]

private theorem app_outputs (leaf : locate g p = some (.object (.node .lapp h))) (fan : locate g n = some o)
    (req : o.request = some q) :
    (∀ b : Bool, locate g (app b.toNat p n) = some (.object (.node .lapp (q.through b h)))) ∧
    (∀ b : Bool, locate g (app (if b then 2 else 3) p n) = some (.front (.node .lapp h) (if b then 0 else 1) q)) := by
  obtain ⟨f,t,l,r⟩ := FrozenSocketOrigins.lapp_outputs h o q req
  constructor <;> intro b <;> cases b <;> simp only [FrozenSocketOrigins.locate,leaf,fan,bind,Option.bind] <;> assumption

private theorem lam_body (leaf : locate g p = some (.object (.node .lam h))) (fan : locate g n = some o)
    (req : o.request = some q) : locate g (lam 3 p n) = some (.front (.node .lam h) 1 q) := by
  simp only [FrozenSocketOrigins.locate,leaf,fan,bind,Option.bind]
  cases q with | mk owner cut uses =>
    cases uses
    simp only [FrozenSocketOrigins.birth,show ((actionOf .lam .dupNeg false).positive == Tag.dupPos) = false from rfl,
      Bool.false_eq_true,↓reduceIte,req]
    rfl

/-- The negative principal inherits the outer request through the sibling
    lambda-body front and the selected auxiliary of the intervening LAPP.
    Its passive object is exactly the gate copy made on the crossed inner
    arm. All four lookups use the same original graph. -/
theorem locations (hit : geometry g k = some d) :
    locate g d.site.body = some (.front (.node .lam d.prior.binder) 1 d.prior.outer) ∧
    locate g d.site.mover = some (.front (.node .lapp d.bodyApp) (if d.site.side then 0 else 1) d.prior.outer) ∧
    locate g d.site.copy = some (.object (.node .lapp d.copy)) ∧
    locate g k.2 = some (.front (.node .lapp d.copy) 0 d.prior.outer) := by
  obtain ⟨key,prior,bodyApp⟩ := geometry_iff.mp hit
  obtain ⟨l,r,m,lp,obj,mv,rq⟩ := GateOperandFront.parents (Or.inl rfl) (GateOperandFront.geometry_iff.mp prior).1
  change Tree.output _ 2 d.site.binder d.site.outer = Tree.output _ 2 l r at lp
  cases lp
  obtain ⟨l,r,n,lp,gate,inner,q⟩ := GateOperandFront.parents (Or.inr rfl) (GateOperandFront.geometry_iff.mp prior).2
  change Tree.output _ 2 d.site.gate d.site.inner = Tree.output _ 2 l r at lp
  cases lp
  have body := lam_body obj mv rq
  have mover := (app_outputs bodyApp body rfl).2 d.site.side
  have copy := (app_outputs gate inner q).1 d.site.side
  exact ⟨body,mover,copy,key ▸ (app_outputs copy mover rfl).2 true⟩

/-- Reading the binder parent and the current negative socket as a pair yields
    the second complete table of tickets. No inherited request comparison or
    source-equality test appears in the decoder. -/
theorem factors (hit : decode g k = some value) :
    ∃ d, geometry g k = some d ∧ value = d.data ∧
      GateOperandFront.decode g d.site.prior = some d.prior.tickets ∧
      GateOperandFront.decode g (d.site.prior.1,k.2) = some d.current := by
  obtain ⟨d,geo,rfl⟩ := decode_iff.mp hit
  obtain ⟨eq,prior,_⟩ := geometry_iff.mp geo
  have now := (locations geo).2.2.2
  let x : GateOperandFront.Geometry := ⟨d.prior.binder,d.prior.outer,d.copy,d.prior.outer⟩
  refine ⟨d,geo,rfl,GateOperandFront.decode_iff.mpr ⟨_,prior,rfl⟩,GateOperandFront.decode_iff.mpr ⟨x,?_,rfl⟩⟩
  apply GateOperandFront.geometry_iff.mpr
  exact ⟨(GateOperandFront.geometry_iff.mp prior).1,⟨⟨_,_,congrArg Prod.snd eq⟩,now⟩⟩

/-- The COMM output reads the physical negative auxiliary with index `side`.
    The selected gate copy has its principal on that very branch of the old
    negative fan. Each object auxiliary runs to the corresponding new front. -/
theorem wiring (b : Bool) : ∃ comm spread,
    nativeRhs false .dupPos .dupNeg = some comm ∧ nativeRhs false .lapp .dupNeg = some spread ∧
    Readback.mate comm (.port (2+b.toNat) 0) = some (.pin (2+b.toNat)) ∧
    (∀ i : Bool, Readback.mate comm (.port (2+b.toNat) (1+i.toNat)) = some (.port i.toNat (1+b.toNat))) ∧
    Readback.mate spread (.port b.toNat 0) = some (.pin (2+b.toNat)) ∧
    (∀ j : Bool, Readback.mate spread (.port b.toNat (1+j.toNat)) = some (.port (2+j.toNat) (1+b.toNat))) ∧
    PropagatedSocket.frontLayout (actionOf .lapp .dupNeg false) (if b then 2 else 3) =
      some (false,if b then 0 else 1,⟨false,true⟩) := by
  cases b <;> exact ⟨_,_,rfl,rfl,rfl,fun i => by cases i <;> rfl,rfl,fun j => by cases j <;> rfl,rfl⟩

theorem original (input : Readback.graphInput? (graphOf g) = some t) (hit : geometry g k = some d) :
    GroupedResidualPins.OriginalFork g t d.prior.outer ∧ GroupedResidualPins.OriginalFork g t d.prior.inner :=
  GateOperandFront.original input (geometry_iff.mp hit).2.1

private theorem members (q : Request) (b : Bool) (h : History) :
    m ∈ (q.through b h).marks ↔ ∃ owner ∈ q.owner.marks, ∃ u ∈ q.uses.get b, ∃ base ∈ (q.copyBase h).marks,
      Lineage.inserted ⟨u,owner.copies⟩ base = m := by
  cases b
  · exact GroupedSocketBirth.members q h (i := false)
  · exact GroupedSocketBirth.members q h (i := true)

/-- An independent outer fork retains the inner copy interval. Subdivision
    by the same fork continues to use the ordinary interval-narrowing rule. -/
theorem retained (d : Geometry) (owners : d.prior.outer.owner ≠ d.prior.inner.owner) :
    d.prior.outer.copyBase d.copy = d.copy := by
  simp [Geometry.copy,GroupedRequestOrigins.Request.through,GroupedRequestOrigins.Request.copyBase,
    GroupedRequestOrigins.History.intervalBase,Ne.symm owners]

/-- If the inner interval is retained, membership of a column ticket is
    exactly a pair of insertions. Both uses are bound to the indicated
    original owners, including when the owners themselves carry copy words. -/
theorem column_provenance (input : Readback.graphInput? (graphOf g) = some t) (hit : geometry g k = some d)
    (keep : d.prior.outer.copyBase d.copy = d.copy) (j : Bool) (m : Mark) :
    m ∈ d.current.negative.get j ↔ ∃ a ∈ d.prior.outer.owner.marks, ∃ u ∈ d.prior.outer.uses.get j,
      ∃ b ∈ d.prior.inner.owner.marks, ∃ v ∈ d.prior.inner.uses.get d.site.side,
      ∃ base ∈ (d.prior.inner.copyBase d.prior.gate).marks,
      Source.binderAt t u = some a.origin ∧ Source.binderAt t v = some b.origin ∧
      m = Lineage.inserted ⟨u,a.copies⟩ (Lineage.inserted ⟨v,b.copies⟩ base) := by
  have axis : d.current.negative.get j = (d.prior.outer.through j d.copy).marks := by cases j <;> rfl
  rw [axis,members,keep]
  obtain ⟨outer,inner⟩ := original input hit
  constructor
  · rintro ⟨a,ha,u,hu,x,hx,rfl⟩
    obtain ⟨b,hb,v,hv,base,hbase,rfl⟩ := (members d.prior.inner d.site.side d.prior.gate).mp hx
    exact ⟨a,ha,u,hu,b,hb,v,hv,base,hbase,(outer.1 j u hu).trans (congrArg some (FrozenRequestBinding.base_mark _ ha).symm),
      (inner.1 _ v hv).trans (congrArg some (FrozenRequestBinding.base_mark _ hb).symm),rfl⟩
  · rintro ⟨a,ha,u,hu,b,hb,v,hv,base,hbase,_,_,rfl⟩
    exact ⟨a,ha,u,hu,_,(members ..).mpr ⟨b,hb,v,hv,base,hbase,rfl⟩,rfl⟩

def colTicket (side j : Bool) : Mark := ⟨BodyPlacementGap.gate,[GroupedResidualPins.outerUse j,GroupedResidualPins.innerUse side]⟩
def current (side : Bool) : Sockets :=
  ⟨GateOperandFront.exampleTickets.positive,⟨[colTicket side false],[colTicket side true]⟩⟩
def «example» (side : Bool) : Data := (side,GateOperandFront.exampleTickets,current side)

private def outerFork : Request :=
  ⟨.source [.fn],GroupedResidualPins.outerUse true,⟨[GroupedResidualPins.outerUse false],[GroupedResidualPins.outerUse true]⟩⟩
private def innerFork : Request :=
  ⟨.source [.arg,.body,.fn],GroupedResidualPins.innerUse true,⟨[GroupedResidualPins.innerUse false],[GroupedResidualPins.innerUse true]⟩⟩

def exampleGeometry (side : Bool) : Geometry :=
  let s : Shape := ⟨side,.input (.lambda [.arg]),.input (.fork [.fn] (GroupedResidualPins.outerUse true)),
    .input (.application BodyPlacementGap.gate),.input (.fork [.arg,.body,.fn] (GroupedResidualPins.innerUse true)),
    .input (.application GateOperandPlacements.argumentBody)⟩
  ⟨s,⟨.source [.arg],outerFork,.source BodyPlacementGap.gate,innerFork⟩,.source GateOperandPlacements.argumentBody⟩

theorem example_retained (b : Bool) :
    (exampleGeometry b).prior.outer.copyBase (exampleGeometry b).copy = (exampleGeometry b).copy := retained _ (by decide +revert)

theorem example_data (b : Bool) : (exampleGeometry b).data = «example» b := by cases b <;> rfl

private def expected (A : Placement) (b : Bool) : Option Geometry :=
  if A BodyPlacementGap.gate || A GateOperandPlacements.argumentBody then none else some (exampleGeometry b)

private def test (A : Placement) := [false,true].all fun b =>
  geometry (compileRoot A src) (GateOperandPlacements.copiedGate b) == expected A b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem finite : (AffinePlacements.markings src).all (fun m => test (AffinePlacements.place m)) = true := by decide +kernel

/-- The fixed producer tree decodes precisely when both passive applications
    have LAPP tags. Liveness on the shorter schedule has a separate marking
    requirement at the enclosing redex. -/
theorem placement (A : Placement) (b : Bool) :
    geometry (compileRoot A src) (GateOperandPlacements.copiedGate b) =
      if A BodyPlacementGap.gate || A GateOperandPlacements.argumentBody then none else some (exampleGeometry b) := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,net⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (hp : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,hp]
  have test_ := List.all_eq_true.mp finite m mem
  change compileRoot (AffinePlacements.place m) src = _ at net
  have one := beq_iff_eq.mp (List.all_eq_true.mp test_ b (by cases b <;> simp))
  simpa only [net,expected,at_ BodyPlacementGap.gate (by decide +kernel),at_ GateOperandPlacements.argumentBody (by decide +kernel)] using one

theorem at_key (marks : BodyPlacementAudit.expected A = true) (body : A GateOperandPlacements.argumentBody = false) (b : Bool) :
    decode (compileRoot A src) (GateOperandPlacements.copiedGate b) = some («example» b) := by
  have gate := (Bool.and_eq_true_iff.mp marks).2
  simp only [Bool.not_eq_true'] at gate
  simp [decode,placement,gate,body,example_data]

end S8S10.PortOrigin.CopiedGateFront
