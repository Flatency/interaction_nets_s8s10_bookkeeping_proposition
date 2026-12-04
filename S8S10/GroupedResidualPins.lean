import S8S10.GroupedSelfBlocked
import S8S10.ReturnForkPartition

namespace S8S10.PortOrigin.GroupedResidualPins

open Source (Addr)
open Development (Mark)
open GroupedRequestOrigins (History Request)
open SocketCausality (Tree)
open FrozenSocketOrigins (locate)
open ProducerBindingTransport (Key)

/-- Read the earlier patch and the passive auxiliary of its positive
    travelling output. The current contact's decision is not an input. -/
def commPort (a : Action) (slot : Nat) : Option Bool := do
  guard (a == actionOf .dupPos .dupNeg false)
  let rhs ← nativeRhs (a.pairing.getD false) a.positive a.negative
  guard (rhs.nodes.lookup slot == some .dupPos)
  let (true,aux,_) ← PropagatedSocket.frontLayout a slot | none
  guard (aux < 2)
  return aux == 1

theorem port_iff : commPort a slot = some side ↔
    a = actionOf .dupPos .dupNeg false ∧ slot = 2 + side.toNat := by
  constructor
  · intro found
    obtain ⟨_,check,_⟩ := Option.bind_eq_some_iff.mp found
    by_cases eq : a = actionOf .dupPos .dupNeg false
    · subst a
      rcases slot with _ | (_ | (_ | (_ | slot))) <;> cases side <;> first | exact ⟨rfl,rfl⟩ | contradiction
    · simp [guard,eq] at check
  · rintro ⟨rfl,rfl⟩
    cases side <;> rfl

/-- The principal goes to the chosen old negative auxiliary. Each own
    auxiliary goes to the corresponding negative copy at that same socket.
    The inherited positive request keeps its two arms in order. -/
theorem wiring (found : commPort a slot = some side) :
    ∃ rhs, nativeRhs (a.pairing.getD false) a.positive a.negative = some rhs ∧
      rhs.nodes.lookup slot = some .dupPos ∧ Readback.mate rhs (.port slot 0) = some (.pin (2 + side.toNat)) ∧
      (∀ i : Bool, Readback.mate rhs (.port slot (1+i.toNat)) = some (.port i.toNat (1+side.toNat))) ∧
      PropagatedSocket.frontLayout a slot = some (true,side.toNat,⟨false,true⟩) := by
  obtain ⟨rfl,rfl⟩ := port_iff.mp found
  cases side <;> exact ⟨_,rfl,rfl,rfl,fun i => by cases i <;> rfl,rfl⟩

/-- Invert an arbitrary inherited front, including LAPP/negative-fan
    and LAM/negative-fan. The actual patch fixes the moving parent,
    the passive object, and the precise permutation of request arms. -/
theorem front_parent (found : locate g (.output a slot l r) = some (.front obj aux req)) :
    ∃ p n parent bs, locate g l = some p ∧ locate g r = some n ∧
      PropagatedSocket.frontLayout a slot = some (a.positive == .dupPos,aux,bs) ∧
      (if a.positive == .dupPos then p else n).request = some parent ∧
      (if a.positive == .dupPos then n else p) = .object obj ∧ req = FrozenSocketOrigins.ordered parent bs := by
  obtain ⟨p,lp,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨n,ln,born⟩ := Option.bind_eq_some_iff.mp h
  unfold FrozenSocketOrigins.birth at born
  dsimp only at born
  obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp born
  obtain ⟨parent,read,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i object eq
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨route,routed,h⟩ := Option.bind_eq_some_iff.mp h
  cases route with
  | copy b => obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h
  | front j bs =>
    cases h
    refine ⟨p,n,parent,bs,lp,ln,?_,read,eq,rfl⟩
    simp only [PropagatedSocket.frontLayout,ok,patch,bind,Option.bind,routed]; rfl

private def lamFront (g : Net Tag) (tree : Tree) (aux : Nat) : Option (History × Request) := do
  let .front (.node .lam h) j q ← locate g tree | none
  guard (j == aux)
  return (h,q)

private theorem lamFront_iff : lamFront g tree aux = some (h,q) ↔
    locate g tree = some (.front (.node .lam h) aux q) := by
  constructor
  · intro hit
    obtain ⟨orig,atO,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    obtain ⟨_,chk,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    unfold guard at chk
    split at chk <;> try contradiction
    cases beq_iff_eq.mp (by assumption : (_ == _) = true)
    exact atO
  · intro got
    simp [lamFront,got,guard]

structure Geometry where
  side : Bool
  binder : History
  bodyLambda : History
  outer : Request
  inner : Request
  deriving Repr, DecidableEq

def Geometry.bodyCopy (d : Geometry) := d.inner.through d.side d.bodyLambda

/-- Match the two earlier lambda fronts to the present body front. Its
    history must be the copy selected on the crossed auxiliary, and its
    moving request must equal the positive parent's inherited request. -/
def geometry (g : Net Tag) (k : Key) : Option Geometry := do
  let .output a slot p n := k.1 | none
  let b ← commPort a slot
  let (binder,outer) ← lamFront g p 0
  let (body,inner) ← lamFront g n 1
  let (current,moving) ← lamFront g k.2 1
  guard (current == inner.through b body && moving == outer)
  return ⟨b,binder,body,outer,inner⟩

/-- The successful parser recovers the three actual earlier source
    histories, including the current negative producer's frozen origin. -/
theorem geometry_iff : geometry g k = some d ↔ ∃ p n,
    k.1 = .output (actionOf .dupPos .dupNeg false) (2+d.side.toNat) p n ∧
    locate g p = some (.front (.node .lam d.binder) 0 d.outer) ∧
    locate g n = some (.front (.node .lam d.bodyLambda) 1 d.inner) ∧
    locate g k.2 = some (.front (.node .lam d.bodyCopy) 1 d.outer) := by
  constructor
  · intro hit
    unfold geometry at hit
    split at hit <;> try contradiction
    rename_i a slot p n top
    obtain ⟨b,port,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨binder,outer⟩,lp,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨body,inner⟩,ln,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨current,moving⟩,lc,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,ok,last⟩ := Option.bind_eq_some_iff.mp tail
    cases last
    obtain ⟨rfl,rfl⟩ := port_iff.mp port
    unfold guard at ok
    split at ok <;> try contradiction
    obtain ⟨rfl,rfl⟩ := (Bool.and_eq_true_iff.mp (by assumption)).imp beq_iff_eq.mp beq_iff_eq.mp
    exact ⟨p,n,top,lamFront_iff.mp lp,lamFront_iff.mp ln,lamFront_iff.mp lc⟩
  · rintro ⟨p,n,top,lp,ln,lc⟩
    simp [geometry,top,port_iff.mpr ⟨rfl,rfl⟩,lamFront_iff.mpr lp,lamFront_iff.mpr ln,
      lamFront_iff.mpr lc,Geometry.bodyCopy,guard]

/-- Each branch list is the arm of an actual compiled input fork. The
    fork's reconstructed order is a permutation of its two auxiliaries. -/
def OriginalFork (g : Net Tag) (t : Term) (q : Request) : Prop :=
  FrozenRequestBinding.Lexical t q ∧ ∃ id d, ∃ order : Bool → Bool,
    Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.fromGraph g) t id = some d ∧
    Function.Surjective order ∧ ∀ b, q.uses.get b = GroupedRequestMachine.absoluteUses d (order b)

theorem original (input : Readback.graphInput? (graphOf g) = some t) (hit : geometry g k = some d) :
    OriginalFork g t d.outer ∧ OriginalFork g t d.inner := by
  obtain ⟨_,_,_,pos,neg,_⟩ := geometry_iff.mp hit
  exact ⟨⟨(FrozenRequestBinding.located input pos).2,ReturnForkPartition.request_origin input pos rfl⟩,
    ⟨(FrozenRequestBinding.located input neg).2,ReturnForkPartition.request_origin input neg rfl⟩⟩

structure Pins where
  positive : Branches Mark
  negative : Branches Mark
  deriving Repr, DecidableEq

private def single : List Mark → Option Mark
  | [m] => some m
  | _ => none

private theorem single_iff : single xs = some m ↔ xs = [m] := by
  rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> simp [single]

def Geometry.pins (d : Geometry) : Option Pins := do
  let row := fun i => single (d.outer.through i d.binder).marks
  let col := fun j => single (d.outer.through j d.bodyCopy).marks
  return ⟨⟨← row false,← row true⟩,⟨← col false,← col true⟩⟩

def decode (g : Net Tag) (k : Key) : Option Pins := (geometry g k).bind Geometry.pins

theorem pins_iff {d : Geometry} {pins : Pins} : d.pins = some pins ↔ ∀ i,
    (d.outer.through i d.binder).marks = [pins.positive.get i] ∧
    (d.outer.through i d.bodyCopy).marks = [pins.negative.get i] := by
  constructor
  · intro hit
    obtain ⟨_,f,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,t,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,l,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,r,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro i
    cases i
    · exact ⟨single_iff.mp f,single_iff.mp l⟩
    · exact ⟨single_iff.mp t,single_iff.mp r⟩
  · intro h
    exact Option.bind_eq_some_iff.mpr ⟨_,single_iff.mpr (h false).1,
      Option.bind_eq_some_iff.mpr ⟨_,single_iff.mpr (h true).1,Option.bind_eq_some_iff.mpr ⟨_,single_iff.mpr (h false).2,
        Option.bind_eq_some_iff.mpr ⟨_,single_iff.mpr (h true).2,rfl⟩⟩⟩⟩

theorem decode_iff : decode g k = some pins ↔ ∃ d, geometry g k = some d ∧ ∀ i,
    (d.outer.through i d.binder).marks = [pins.positive.get i] ∧
    (d.outer.through i d.bodyCopy).marks = [pins.negative.get i] := by
  simp only [decode,Option.bind_eq_some_iff,pins_iff]

def outerUse (i : Bool) : Addr := [.fn,.body,.body] ++ (if i then [.arg] else [.fn,.arg])
def innerUse (b : Bool) : Addr := [.arg,.body,.fn,.body,if b then .arg else .fn]
def bodyLambda : Addr := [.arg,.body,.arg,.fn,.body]
def rowTicket (i : Bool) : Mark := ⟨[.arg],[outerUse i]⟩
def colTicket (b j : Bool) : Mark := ⟨bodyLambda,[outerUse j,innerUse b]⟩

/-- Address-named source parents of both concrete keys, without referring
    to any node allocation in their common interaction trace. -/
def sourceTree (b : Bool) : Key :=
  let lamCut := actionOf .lam .dupNeg false
  let old : Tree := .input (.lambda [.arg])
  let gate : Tree := .input (.lambda bodyLambda)
  let app : Tree := .input (.application [.arg,.body,.fn,.body])
  let outer : Tree := .input (.fork [.fn] (outerUse true))
  let inner : Tree := .input (.fork [.arg,.body,.fn] (innerUse true))
  (.output (actionOf .dupPos .dupNeg false) (2+b.toNat) (.output lamCut 2 old outer) (.output lamCut 3 gate inner),
   .output lamCut 3 (.output lamCut b.toNat gate inner)
     (.output (actionOf .lapp .dupNeg false) (if b then 2 else 3) app (.output lamCut 3 old outer)))

theorem tree_at_pair (b : Bool) : GroupedSelfBlocked.pair b = sourceTree b := by cases b <;> decide +kernel

theorem lapp_route (b : Bool) :
    PropagatedSocket.frontLayout (actionOf .lapp .dupNeg false) (if b then 2 else 3) =
      some (false,if b then 0 else 1,⟨false,true⟩) := by cases b <;> rfl

def examplePins (b : Bool) : Pins :=
  ⟨⟨rowTicket false,rowTicket true⟩,⟨colTicket b false,colTicket b true⟩⟩

theorem at_pair (b : Bool) :
    decode GroupedSelfConsequences.seed.net (GroupedSelfBlocked.pair b) = some (examplePins b) := by
  cases b <;> decide +kernel

theorem positive_at (b i : Bool) : (examplePins b).positive.get i = rowTicket i := by cases i <;> rfl
theorem negative_at (b i : Bool) : (examplePins b).negative.get i = colTicket b i := by cases i <;> rfl

end S8S10.PortOrigin.GroupedResidualPins
