import S8S10.GroupedEagerResidualGap
import S8S10.GroupedResidualSeparation

namespace S8S10.PortOrigin.EagerBodyPins

open Source (Addr)
open Development (Mark)
open GroupedRequestOrigins (History Request)
open SocketCausality (Tree)
open FrozenSocketOrigins (locate)
open ProducerBindingTransport (Key)

/-- The current body and the earlier binder are the two travelling outputs
    of the same lambda spread, with identical parents. The crossed body may
    belong to a copy of another lambda. -/
structure Shape where
  side : Bool
  owner : Addr
  outerFan : Tree
  gate : Tree
  innerFan : Tree
  deriving DecidableEq, Repr

abbrev spread (slot : Nat) (p n : Tree) := Tree.output (actionOf .lam .dupNeg false) slot p n
def Shape.binder (d : Shape) := spread 2 (.input (.lambda d.owner)) d.outerFan
def Shape.crossed (d : Shape) := spread 3 d.gate d.innerFan
def Shape.body (d : Shape) := spread 3 (.input (.lambda d.owner)) d.outerFan
def Shape.key (d : Shape) : Key :=
  (.output (actionOf .dupPos .dupNeg false) (2+d.side.toNat) d.binder d.crossed,d.body)

def shape (k : Key) : Option Shape := do
  let .output a s (.output _ _ (.input (.lambda owner)) outer) (.output _ _ gate inner) := k.1 | none
  let side ← GroupedResidualPins.commPort a s
  let d : Shape := ⟨side,owner,outer,gate,inner⟩
  guard (k == d.key)
  return d

theorem shape_iff : shape k = some d ↔ k = d.key := by
  constructor
  · intro hit
    unfold shape at hit
    split at hit <;> try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold guard at ok
    split at ok <;> try contradiction
    exact beq_iff_eq.mp (by assumption)
  · rintro rfl
    cases d with
    | mk side owner outer gate inner =>
      simp only [Shape.key,Shape.binder,Shape.crossed,shape,GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩,
        bind,Option.bind,beq_self_eq_true,guard,↓reduceIte]
      rfl

private def lamFront (g : Net Tag) (tree : Tree) (aux : Nat) : Option (History × Request) := do
  let .front (.node .lam h) j q ← locate g tree | none
  guard (j == aux)
  return (h,q)

private theorem lamFront_iff : lamFront g tree aux = some (h,q) ↔
    locate g tree = some (.front (.node .lam h) aux q) := by
  constructor
  · intro hit
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    unfold guard at ok
    split at ok <;> try contradiction
    cases beq_iff_eq.mp (by assumption : (_ == _) = true)
    assumption
  · intro hit
    simp [lamFront,hit,guard]

structure Geometry where
  site : Shape
  gate : History
  outer : Request
  inner : Request
  deriving Repr, DecidableEq

def geometry (g : Net Tag) (k : Key) : Option Geometry := do
  let x ← shape k
  let (owner,outer) ← lamFront g x.binder 0
  guard (owner == .source x.owner)
  let (gate,inner) ← lamFront g x.crossed 1
  return ⟨x,gate,outer,inner⟩

theorem geometry_iff : geometry g k = some d ↔ k = d.site.key ∧
    locate g d.site.binder = some (.front (.node .lam (.source d.site.owner)) 0 d.outer) ∧
    locate g d.site.crossed = some (.front (.node .lam d.gate) 1 d.inner) := by
  constructor
  · intro hit
    obtain ⟨x,site,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨m,outer⟩,pos,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨gate,inner⟩,neg,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold guard at ok
    split at ok <;> try contradiction
    cases beq_iff_eq.mp (by assumption : (m == History.source _) = true)
    exact ⟨shape_iff.mp site,lamFront_iff.mp pos,lamFront_iff.mp neg⟩
  · rintro ⟨site,pos,neg⟩
    simp [geometry,shape_iff.mpr site,lamFront_iff.mpr pos,lamFront_iff.mpr neg,guard]

/-- The body producer is the sibling of the earlier binder producer.
    Its moving request is the same ordered original fork. -/
theorem body (hit : geometry g k = some d) :
    locate g k.2 = some (.front (.node .lam (.source d.site.owner)) 1 d.outer) := by
  obtain ⟨rfl,pos,_⟩ := geometry_iff.mp hit
  obtain ⟨p,n,q,bs,hp,hn,layout,request,pas,ord⟩ := GroupedResidualPins.front_parent pos
  change some (false,0,⟨false,true⟩) = some (false,0,bs) at layout
  cases layout
  change p = _ at pas
  change n.request = some q at request
  subst p
  change locate g (spread 3 (.input (.lambda d.site.owner)) d.site.outerFan) = _
  rw [FrozenSocketOrigins.locate,hp,hn]
  simp only [bind,Option.bind]
  unfold FrozenSocketOrigins.birth
  simp only [show ((actionOf .lam .dupNeg false).positive == Tag.dupPos) = false from rfl,
    Bool.false_eq_true,↓reduceIte,request]
  rw [ord]
  rfl

theorem original (input : Readback.graphInput? (graphOf g) = some t) (hit : geometry g k = some d) :
    GroupedResidualPins.OriginalFork g t d.outer ∧ GroupedResidualPins.OriginalFork g t d.inner := by
  obtain ⟨_,pos,neg⟩ := geometry_iff.mp hit
  exact ⟨⟨(FrozenRequestBinding.located input pos).2,ReturnForkPartition.request_origin input pos rfl⟩,
    ⟨(FrozenRequestBinding.located input neg).2,ReturnForkPartition.request_origin input neg rfl⟩⟩

/-- The two row marks are the outer binder and the precise gate on the
    crossed inner arm. Each column mark names the body of its outer lambda. -/
structure Pins where
  owner : Branches Mark
  gate : Branches Mark
  body : Branches Mark
  deriving Repr, DecidableEq

def Geometry.cross (d : Geometry) : GroupedResidualPins.Geometry :=
  ⟨d.site.side,.source d.site.owner,d.gate,d.outer,d.inner⟩

/-- An enclosing request can narrow a previous interval for the same
    binder. This reader needs an actual surviving inner copy. -/
def Geometry.retained (d : Geometry) : Bool :=
  let h := d.inner.through d.site.side d.gate
  d.outer.copyBase h == h

def decode (g : Net Tag) (k : Key) : Option Pins := do
  let d ← geometry g k
  guard d.retained
  let pair ← d.cross.pins
  return ⟨pair.positive,pair.negative,pair.positive⟩

theorem decode_iff : decode g k = some pins ↔ ∃ d, geometry g k = some d ∧
    d.retained = true ∧ pins.body = pins.owner ∧ ∀ i,
      (d.outer.through i (.source d.site.owner)).marks = [pins.owner.get i] ∧
      (d.outer.through i (d.inner.through d.site.side d.gate)).marks = [pins.gate.get i] := by
  constructor
  · intro h
    obtain ⟨d,geo,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pair,pin,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold guard at ok
    split at ok <;> try contradiction
    exact ⟨d,geo,by assumption,rfl,GroupedResidualPins.pins_iff.mp pin⟩
  · rintro ⟨d,geo,keep,same,marks⟩
    obtain ⟨ow,gt,bd⟩ := pins
    dsimp only at same
    subst bd
    unfold decode
    rw [geo]
    simp only [bind,Option.bind,keep,guard,↓reduceIte,pure]
    rw [show d.cross.pins = some ⟨ow,gt⟩ from GroupedResidualPins.pins_iff.mpr marks]

private theorem members (q : Request) (b : Bool) (h : History) :
    m ∈ (q.through b h).marks ↔ ∃ o ∈ q.owner.marks, ∃ u ∈ q.uses.get b, ∃ a ∈ (q.copyBase h).marks,
      Lineage.inserted ⟨u,o.copies⟩ a = m := by
  cases b
  · exact GroupedSocketBirth.members q h (i := false)
  · exact GroupedSocketBirth.members q h (i := true)

/-- Every gate ticket contains the actual selected inner use and its
    enclosing outer use. The same outer use builds the binder ticket on
    that physical arm. Both are lexically bound in the decoded input. -/
theorem provenance (input : Readback.graphInput? (graphOf g) = some t) (hit : decode g k = some pins)
    (i : Bool) : ∃ d, geometry g k = some d ∧ ∃ o ∈ d.outer.owner.marks, ∃ u ∈ d.outer.uses.get i,
      ∃ q ∈ d.inner.owner.marks, ∃ v ∈ d.inner.uses.get d.site.side, ∃ b ∈ (d.inner.copyBase d.gate).marks,
      Source.binderAt t u = some o.origin ∧ Source.binderAt t v = some q.origin ∧
      pins.owner.get i = Lineage.inserted ⟨u,o.copies⟩ ⟨d.site.owner,[]⟩ ∧
      pins.body.get i = pins.owner.get i ∧
      pins.gate.get i = Lineage.inserted ⟨u,o.copies⟩ (Lineage.inserted ⟨v,q.copies⟩ b) := by
  obtain ⟨d,geo,retained,same,marks⟩ := decode_iff.mp hit
  obtain ⟨own,gate⟩ := marks i
  have keep := beq_iff_eq.mp retained
  have mem : pins.gate.get i ∈ (d.outer.through i (d.inner.through d.site.side d.gate)).marks := by simp [gate]
  obtain ⟨o,ho,u,hu,a,ha,ea⟩ := (members ..).mp mem
  rw [keep] at ha
  obtain ⟨q,hq,v,hv,b,hb,eb⟩ := (members ..).mp ha
  have ow : Lineage.inserted ⟨u,o.copies⟩ ⟨d.site.owner,[]⟩ ∈ (d.outer.through i (.source d.site.owner)).marks :=
    (members ..).mpr ⟨o,ho,u,hu,_,List.mem_singleton_self _,rfl⟩
  rw [own,List.mem_singleton] at ow
  obtain ⟨ox,ix⟩ := original input geo
  exact ⟨d,geo,o,ho,u,hu,q,hq,v,hv,b,hb,
    (ox.1 i u hu).trans (congrArg some (FrozenRequestBinding.base_mark _ ho).symm),
    (ix.1 _ v hv).trans (congrArg some (FrozenRequestBinding.base_mark _ hq).symm),
    ow.symm,congrArg (fun a : Branches Mark => a.get i) same,eb ▸ ea.symm⟩

def examplePins : Pins :=
  let axis (f : Bool → Mark) : Branches Mark := ⟨f false,f true⟩
  ⟨axis GroupedResidualSource.rowTicket,axis (GroupedResidualSource.colTicket false),axis GroupedResidualSource.rowTicket⟩

theorem at_producer : decode GroupedEagerResidualGap.g GroupedEagerResidualGap.producer = some examplePins := by
  decide +kernel

theorem owner_at (i : Bool) : examplePins.owner.get i = GroupedResidualSource.rowTicket i := by cases i <;> rfl
theorem gate_at (i : Bool) : examplePins.gate.get i = GroupedResidualSource.colTicket false i := by cases i <;> rfl
theorem body_at (i : Bool) : examplePins.body.get i = GroupedResidualSource.rowTicket i := by cases i <;> rfl

/-- A previous COMM between travelling fronts has no passive source
    object. Neither positive parent is an input node for a cut window. -/
theorem no_frozen (hit : geometry g k = some d) : locate g k.1 = none := by
  obtain ⟨rfl,pos,neg⟩ := geometry_iff.mp hit
  change locate g (.output _ _ d.site.binder d.site.crossed) = none
  rw [FrozenSocketOrigins.locate,pos,neg]
  rfl

theorem no_window (g : Net Tag) (x : Shape) : LampingBinderCut.window g x.key = none := by
  obtain ⟨side,owner,outer,gate,inner⟩ := x
  cases side <;> rfl

private theorem crossed_not_fork (x : Shape) (f : DynamicBinderPorts.Fork) :
    DynamicBinderPorts.decode g x.crossed ≠ some (.fork f) := by
  intro h
  change (do
    let p ← DynamicBinderPorts.decode g x.gate
    let n ← DynamicBinderPorts.decode g x.innerFan
    DynamicBinderPorts.output (actionOf .lam .dupNeg false) 3 p n) = _ at h
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases p <;> cases n <;> cases h

theorem no_copied_pin (g : Net Tag) (x : Shape) (i : Bool) :
    DynamicCopySockets.pin g x.key.1 i = none := by
  have off : DynamicCopySockets.focus g x.crossed .dupNeg x.side.toNat = none := by
    cases lab : DynamicBinderPorts.decode g x.crossed with
    | none => cases x.side <;> simp [DynamicCopySockets.focus,lab]
    | some val =>
      cases val with
      | fork f => exact (crossed_not_fork x f lab).elim
      | moving | front | object => cases x.side <;> simp [DynamicCopySockets.focus,lab]
  obtain ⟨_,_,_,_,_,port⟩ := GroupedResidualPins.wiring
    (show GroupedResidualPins.commPort (actionOf .dupPos .dupNeg false) (2+x.side.toNat) = some x.side from
      GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩)
  simp only [Shape.key,DynamicCopySockets.pin,port,bind,Option.bind,↓reduceIte]
  cases DynamicCopySockets.request g x.binder <;> simp [off,actionOf]

/-- The former residual reader requires a copied gate on the current
    negative port. The history at this port is the original outer lambda. -/
theorem no_residual (hit : geometry g k = some d) : GroupedResidualPins.decode g k = none := by
  cases old : GroupedResidualPins.decode g k with
  | none => rfl
  | some p =>
    obtain ⟨z,read,_⟩ := GroupedResidualPins.decode_iff.mp old
    obtain ⟨_,_,_,_,_,copied⟩ := GroupedResidualPins.geometry_iff.mp read
    cases (body hit).symm.trans copied

theorem no_old (ct : t.Closed) (hit : decode g k = some pins) :
    ¬ GroupedResidualReports.raw t g k ps w := by
  obtain ⟨d,geo,_⟩ := decode_iff.mp hit
  obtain ⟨rfl,_,_⟩ := geometry_iff.mp geo
  rintro (((binder|copied)|local_)|prior)
  · apply ReturnCoverageAudit.missing_no_report ct _ binder
    simp [ReturnCoverageAudit.missing,MultiOwnerBodyReturn.fromKey,NativeBinderSocketRead.decode,
      GroupedLambdaSockets.fromKey,GroupedLambdaSockets.front,InputGraphSocketBindings.exposure,
      no_frozen geo,no_window]
  · exact CopiedReturnCalls.silent (j := false) (Or.inl (no_copied_pin g d.site false)) copied
  · obtain ⟨_,_,_,_,win,_⟩ := local_
    simp [no_window] at win
  · obtain ⟨_,_,dec,_⟩ := prior
    simp [no_residual geo] at dec

/-- Even a previous report that selected no decision excludes every new
    set of tickets on this key. No source script is fixed on either side. -/
theorem at_old (ct : t.Closed) (rd : GroupedResidualReports.raw t g k ps w) : decode g k = none := by
  cases h : decode g k with
  | none => rfl
  | some p => exact (no_old ct h rd).elim

end S8S10.PortOrigin.EagerBodyPins
