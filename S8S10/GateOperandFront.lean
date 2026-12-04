import S8S10.BodyPlacementAudit

namespace S8S10.PortOrigin.GateOperandFront

open Source (Addr)
open Development (Mark)
open GroupedRequestOrigins (History Request)
open FrozenSocketOrigins (locate)
open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open GroupedLambdaSockets (Sockets)
open GroupedSelfLive (src)

private def layout (tag : Tag) : Tree → Bool
  | .output a 2 _ _ => a == actionOf tag .dupNeg false
  | _ => false

private theorem layout_iff : layout tag tree = true ↔ ∃ p n, tree = .output (actionOf tag .dupNeg false) 2 p n := by
  constructor
  · intro h
    cases tree with
    | input => contradiction
    | output a slot p n =>
      rcases slot with _ | (_ | (_ | (_ | s))) <;> try contradiction
      exact ⟨p,n,beq_iff_eq.mp h ▸ rfl⟩
  · rintro ⟨p,n,rfl⟩
    simp [layout]

private def front (g : Net Tag) (tag : Tag) (tree : Tree) : Option (History × Request) := do
  guard (layout tag tree)
  let .front (.node actual h) 0 q ← locate g tree | none
  guard (actual == tag)
  return (h,q)

def FrontAt (g : Net Tag) (tag : Tag) (tree : Tree) (h : History) (q : Request) : Prop :=
  (∃ p n, tree = .output (actionOf tag .dupNeg false) 2 p n) ∧
    locate g tree = some (.front (.node tag h) 0 q)

private theorem front_iff : front g tag tree = some (h,q) ↔ FrontAt g tag tree h q := by
  constructor
  · intro hit
    obtain ⟨_,mask,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,found,tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail <;> try contradiction
    obtain ⟨_,tagOk,last_⟩ := Option.bind_eq_some_iff.mp tail
    cases last_
    unfold guard at mask tagOk
    split at mask <;> try contradiction
    split at tagOk <;> try contradiction
    obtain rfl := beq_iff_eq.mp (by assumption : (_ == tag) = true)
    exact ⟨layout_iff.mp (by assumption),found⟩
  · rintro ⟨mask,found⟩
    simp [front,layout_iff.mpr mask,found,guard]

structure Geometry where
  binder : History
  outer : Request
  gate : History
  inner : Request
  deriving DecidableEq, Repr

/-- Both parents can already have copy histories. The native output at slot 2
    must be on the binder auxiliary of a lambda and the operand auxiliary of a
    suspended application, respectively. -/
def geometry (g : Net Tag) (k : Key) : Option Geometry := do
  let (binder,outer) ← front g .lam k.1
  let (gate,inner) ← front g .lapp k.2
  return ⟨binder,outer,gate,inner⟩

theorem geometry_iff : geometry g k = some d ↔
    FrontAt g .lam k.1 d.binder d.outer ∧ FrontAt g .lapp k.2 d.gate d.inner := by
  constructor
  · intro hit
    obtain ⟨⟨_,_⟩,pos,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,neg,last_⟩ := Option.bind_eq_some_iff.mp tail
    cases last_
    exact ⟨front_iff.mp pos,front_iff.mp neg⟩
  · rintro ⟨pos,neg⟩
    simp [geometry,front_iff.mpr pos,front_iff.mpr neg]

/-- The principal is attached to the passive object's old first auxiliary.
    The two auxiliary wires attach to that same auxiliary on the two copies.
    Following their principals back to the old fan pins recovers the branch
    order. The bit supplied to either earlier interaction is immaterial. -/
theorem wiring (tag : Tag) (kind : tag = .lam ∨ tag = .lapp) (bit : Bool) :
    ∃ rhs, nativeRhs bit tag .dupNeg = some rhs ∧
      rhs.nodes.lookup 2 = some (if tag == .lam then .dupPos else Tag.dupNeg) ∧
      Readback.mate rhs (.port 2 0) = some (.pin 0) ∧
      (∀ i : Bool, Readback.mate rhs (.port 2 (1+i.toNat)) = some (.port i.toNat 1) ∧
        Readback.mate rhs (.port i.toNat 0) = some (.pin (2+i.toNat))) ∧
      PropagatedSocket.frontLayout (actionOf tag .dupNeg bit) 2 = some (false,0,⟨false,true⟩) := by
  rcases kind with rfl | rfl <;> cases bit <;> exact ⟨_,rfl,rfl,rfl,fun i => by cases i <;> exact ⟨rfl,rfl⟩,rfl⟩

/-- Recover the actual passive parent and its ordered request in the same
    graph. No equality between the two source owners is required. -/
theorem parents (kind : tag = .lam ∨ tag = .lapp) (hit : FrontAt g tag tree h q) :
    ∃ p n moving, tree = .output (actionOf tag .dupNeg false) 2 p n ∧
      locate g p = some (.object (.node tag h)) ∧ locate g n = some moving ∧ moving.request = some q := by
  obtain ⟨⟨p,n,rfl⟩,hit⟩ := hit
  obtain ⟨x,y,r,bs,hx,hy,route,req,passive,ord⟩ := GroupedResidualPins.front_parent hit
  rcases kind with rfl | rfl <;>
    change some (false,0,⟨false,true⟩) = some (false,0,bs) at route <;>
    cases route <;>
    change x = _ at passive <;>
    change y.request = some r at req <;>
    subst x <;> cases r with | mk own cut uses =>
      cases uses <;> exact ⟨p,n,y,rfl,hx,hy,ord ▸ req⟩

/-- Membership on each axis originates in a lexical fork of the compiled
    input, with its two groups recovered from the actual compiler partition. -/
theorem original (input : Readback.graphInput? (graphOf g) = some t) (hit : geometry g k = some d) :
    GroupedResidualPins.OriginalFork g t d.outer ∧ GroupedResidualPins.OriginalFork g t d.inner := by
  obtain ⟨⟨_,pos⟩,⟨_,neg⟩⟩ := geometry_iff.mp hit
  exact ⟨⟨(FrozenRequestBinding.located input pos).2,ReturnForkPartition.request_origin input pos rfl⟩,
    ⟨(FrozenRequestBinding.located input neg).2,ReturnForkPartition.request_origin input neg rfl⟩⟩

/-- Column tickets name the application. Its first auxiliary selects the
    argument in a later source observation, even after further source copies. -/
def Geometry.tickets (d : Geometry) : Sockets :=
  ⟨GroupedSocketBirth.axis d.outer d.binder,GroupedSocketBirth.axis d.inner d.gate⟩

def decode (g : Net Tag) (k : Key) : Option Sockets := (geometry g k).map Geometry.tickets

theorem decode_iff : decode g k = some tickets ↔ ∃ d, geometry g k = some d ∧ tickets = d.tickets := by
  simp only [decode,Option.map_eq_some_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem provenance (input : Readback.graphInput? (graphOf g) = some t) (hit : decode g k = some tickets) :
    ∃ d, geometry g k = some d ∧ ∀ (side i : Bool) m,
      m ∈ (if side then tickets.negative else tickets.positive).get i ↔
      let q := if side then d.inner else d.outer
      let h := if side then d.gate else d.binder
      ∃ o ∈ q.owner.marks, ∃ u ∈ q.uses.get i, ∃ b ∈ (q.copyBase h).marks,
        Source.binderAt t u = some o.origin ∧ m = Lineage.inserted ⟨u,o.copies⟩ b := by
  obtain ⟨d,geo,rfl⟩ := decode_iff.mp hit
  refine ⟨d,geo,?_⟩
  have one (q : Request) (h : History) (lex : FrozenRequestBinding.Lexical t q) (i : Bool) (m : Mark) :
      m ∈ (GroupedSocketBirth.axis q h).get i ↔ ∃ o ∈ q.owner.marks, ∃ u ∈ q.uses.get i, ∃ b ∈ (q.copyBase h).marks,
        Source.binderAt t u = some o.origin ∧ m = Lineage.inserted ⟨u,o.copies⟩ b := by
    rw [GroupedSocketBirth.members]
    constructor
    · rintro ⟨o,ho,u,hu,b,hb,rfl⟩
      exact ⟨o,ho,u,hu,b,hb,(lex i u hu).trans (congrArg some (FrozenRequestBinding.base_mark _ ho).symm),rfl⟩
    · rintro ⟨o,ho,u,hu,b,hb,_,rfl⟩
      exact ⟨o,ho,u,hu,b,hb,rfl⟩
  obtain ⟨outer,inner⟩ := original input geo
  intro side i m
  cases side
  · exact one _ _ outer.1 i m
  · exact one _ _ inner.1 i m

/-- The outermost native spreads can be checked before looking up either
    parent in a graph. This test also rules out keys from unrelated runs. -/
def possible (k : Key) : Bool := layout .lam k.1 && layout .lapp k.2

theorem necessary (hit : decode g k = some tickets) : possible k = true := by
  obtain ⟨d,geo,_⟩ := decode_iff.mp hit
  obtain ⟨pos,neg⟩ := geometry_iff.mp geo
  exact Bool.and_eq_true_iff.mpr ⟨layout_iff.mpr pos.1,layout_iff.mpr neg.1⟩

theorem silent (off : possible k = false) (g : Net Tag) : decode g k = none := by
  cases got : decode g k with
  | none => rfl
  | some t => exact Bool.noConfusion (off.symm.trans (necessary got))

/-- These producer pairs have neither a lambda body at the negative socket
    nor a previous COMM at the positive socket. -/
theorem excludes (hit : decode g k = some tickets) (t : Term) (i : Bool) :
    MultiOwnerBodyReturn.fromKey t g k = none ∧ GroupedLambdaSockets.fromKey g k = none ∧
    DynamicCopySockets.pin g k.1 i = none ∧ GroupedResidualPins.decode g k = none ∧
    EagerBodyPins.decode g k = none := by
  obtain ⟨d,geo,_⟩ := decode_iff.mp hit
  obtain ⟨⟨⟨p,n,ap⟩,pos⟩,⟨_,neg⟩⟩ := geometry_iff.mp geo
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [MultiOwnerBodyReturn.fromKey,MultiOwnerBodyReturn.focus?,pos,neg]
  · simp [GroupedLambdaSockets.fromKey,GroupedLambdaSockets.front,pos,neg,guard]
  · rw [ap]
    change (do
      let q ← DynamicCopySockets.request g n
      let (m,child) ← (none : Option (Mark × Addr))
      pure (DynamicCopySockets.Pin.mk q.owner (q.uses.get ((⟨false,true⟩ : Branches Bool).get i)) m child)) = none
    cases DynamicCopySockets.request g n <;> rfl
  · apply GroupedResidualSeparation.silent _ g
    simp only [GroupedResidualSeparation.possible,ap]
    rfl
  · cases ok : EagerBodyPins.decode g k with
    | none => rfl
    | some pins =>
      obtain ⟨x,eg,_⟩ := EagerBodyPins.decode_iff.mp ok
      have key := (EagerBodyPins.geometry_iff.mp eg).1
      have clash := ap.symm.trans (congrArg Prod.fst key)
      cases clash

def rowTicket (i : Bool) : Mark := ⟨[.arg],[GroupedResidualPins.outerUse i]⟩
def colTicket (j : Bool) : Mark := ⟨BodyPlacementGap.gate,[GroupedResidualPins.innerUse j]⟩
def exampleTickets : Sockets :=
  ⟨⟨[rowTicket false],[rowTicket true]⟩,⟨[colTicket false],[colTicket true]⟩⟩

theorem row_at (i : Bool) : exampleTickets.positive.get i = [rowTicket i] := by cases i <;> rfl
theorem col_at (j : Bool) : exampleTickets.negative.get j = [colTicket j] := by cases j <;> rfl

private def expectedTickets (A : Placement) : Option Sockets := if A BodyPlacementGap.gate then none else some exampleTickets

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem audit : (AffinePlacements.markings src).all (fun m =>
    let A := AffinePlacements.place m
    decode (compileRoot A src) BodyPlacementGap.producer == expectedTickets A) = true := by decide +kernel

/-- For this fixed causal tree the gate's placement suffices to determine
    decoding on every input marking. The independent eager mark is needed
    for the five-step native schedule that brings the pair together. -/
theorem placement (A : Placement) : decode (compileRoot A src) BodyPlacementGap.producer =
    (if A BodyPlacementGap.gate then none else some exampleTickets) := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,eq⟩ := AffinePlacements.filtered_marking src A
  have atGate : AffinePlacements.place m BodyPlacementGap.gate = A BodyPlacementGap.gate := by
    have inside : BodyPlacementGap.gate ∈ AffinePlacements.appPaths [] src := by decide +kernel
    simp [AffinePlacements.place,m,inside]
  have check := List.all_eq_true.mp audit m mem
  change (decode (compileRoot _ src) BodyPlacementGap.producer == expectedTickets _) = true at check
  rw [← eq]
  simpa only [expectedTickets,atGate] using beq_iff_eq.mp check

theorem at_producer (A : Placement) (marks : BodyPlacementAudit.expected A = true) :
    decode (compileRoot A src) BodyPlacementGap.producer = some exampleTickets := by
  have gate := (Bool.and_eq_true_iff.mp marks).2
  simp only [placement, Bool.not_eq_true'] at *
  simp [gate]

end S8S10.PortOrigin.GateOperandFront
