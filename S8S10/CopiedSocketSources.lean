import S8S10.SourceSocketPins

namespace S8S10.PortOrigin.CopiedSocketSources

open Source (Addr)
open Development (Mark)
open ProducerBindingTransport (Key)
open SocketCausality (Tree)
open SourceSocketPins (mover covers Request)
open CopyScopeHistory (Pins mark)
open SubdividedSourcePorts (copySide)

/-- Follow the wire from an auxiliary of a copied object to its newborn fan.
    That fan's principal determines the old object auxiliary. -/
def backward (rhs : Net Tag) (left : Bool) (obj : Tag) (slot aux : Nat) (branch : Bool) : Option Nat := do
  guard (rhs.nodes.lookup slot == some obj)
  let .port front port ← Readback.mate rhs (.port slot (1+aux)) | none
  guard (port == 1 || port == 2)
  let .front old order ← GroupedRequestOrigins.route rhs left obj front | none
  guard (order.get (port == 2) == branch)
  return old

theorem backward_wire (yes : backward rhs left obj slot aux branch = some old) :
    ∃ front port order, Readback.mate rhs (.port slot (1+aux)) = some (.port front port) ∧
      (port = 1 ∨ port = 2) ∧ GroupedRequestOrigins.route rhs left obj front = some (.front old order) ∧
      order.get (port == 2) = branch := by
  obtain ⟨_,_,yes⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨point,mate,yes⟩ := Option.bind_eq_some_iff.mp yes
  cases point with
  | pin _ => contradiction
  | port front port =>
    obtain ⟨_,physical,yes⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨route,wire,yes⟩ := Option.bind_eq_some_iff.mp yes
    cases route with
    | copy _ => contradiction
    | front prior order =>
      obtain ⟨_,side,eq⟩ := Option.bind_eq_some_iff.mp yes
      cases eq
      refine ⟨_,_,_,mate,?_,wire,by simpa [guard] using side⟩
      by_cases one : port = 1
      · exact Or.inl one
      · exact Or.inr (by simpa [guard,one] using physical)

private def seedFocus (t : Term) (g : Net Tag) (obj : SocketCausality.Object) (tag : Tag) (aux : Nat) := do
  let (id,tag') ← SocketCausality.resolve g obj
  guard (tag == tag')
  let syntaxAt := fun key => (syntaxLocations g [] (.port 0 0) t).lookup key
  PropagatedSocket.focus syntaxAt (Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.fromGraph g) t) [] id tag aux

/-- Keep an original use only if it is in the branch selected by every
    intervening copy of that same caller. This is a subpartition of one
    substitution and introduces no new dynamic call. -/
def restrict (g : Net Tag) (caller : Addr) (uses : List Addr) (moving : Tree) (b : Bool) : Bool :=
  mover moving == some caller && (SocketCausality.groups g moving b).any (fun allowed => uses.all allowed.contains)

theorem restrict_use (h : restrict g caller uses moving b = true) :
    mover moving = some caller ∧ ∃ allowed, SocketCausality.groups g moving b = some allowed ∧
      ∀ u ∈ uses, u ∈ allowed := by
  simp only [restrict,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true_iff_get] at h
  obtain ⟨own,has,all⟩ := h
  exact ⟨own,_,(Option.some_get has).symm,fun u mem => List.contains_iff_mem.mp (List.all_eq_true.mp all u mem)⟩

def focus (t : Term) (g : Net Tag) (caller : Addr) (uses : List Addr) : Tree → Tag → Nat → Option (List Addr)
  | .input obj,tag,aux => seedFocus t g obj tag aux
  | .output a slot p n,tag,aux => do
    let left := a.positive == .dupPos
    guard (left || a.negative == .dupNeg)
    guard ((if left then a.negative else a.positive) == tag)
    let branch ← copySide a slot left tag
    guard (restrict g caller uses (if left then p else n) branch)
    let rhs ← nativeRhs (a.pairing.getD false) a.positive a.negative
    let prev ← backward rhs left tag slot aux branch
    if left then focus t g caller uses n tag prev else focus t g caller uses p tag prev

def socket (t : Term) (g : Net Tag) (caller : Addr) (tree : Tree) (b : Bool) : Option PropagatedSocket.Socket := do
  let .output a k p n := tree | none
  let (left,aux,_) ← PropagatedSocket.frontLayout a k
  let uses ← SocketCausality.groups g tree b
  let roots ← focus t g caller uses (if left then n else p) (if left then a.negative else a.positive) aux
  return ⟨roots,uses⟩

def subsetPins (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let caller ← mover k.1
  guard (mover k.2 == some caller)
  SourceSocketPins.fromSockets t caller (← socket t g caller k.1 false) (← socket t g caller k.1 true)
    (← socket t g caller k.2 false) (← socket t g caller k.2 true)

/-- The variable at the other end of the identity's binder wire is copied
    by precisely the same substitution as the lambda. Track both marks
    through the chosen native branch, even if the beta that later uses
    this identity has not yet been contracted in the source. -/
def identity (t : Term) (g : Net Tag) : Tree → Option (Mark × Mark)
  | .input (.lambda path) => do
    guard (Source.subtermAt t path == some (.lam (.var 0)))
    let (id,.lam) ← SocketCausality.resolve g (.lambda path) | none
    guard (g.HasWire (.port id 1) (.port id 2))
    return (mark path,mark (path ++ [.body]))
  | .input _ => none
  | .output a slot obj req => do
    guard (a == RecursiveCopyScope.lamCopy)
    let b ← copySide a slot false .lam
    let f ← SourceSocketPins.request t g req
    let [use] := f.uses.get b | none
    let (owner,leaf) ← identity t g obj
    return (Lineage.inserted use owner,Lineage.inserted use leaf)

private def side (t : Term) (g : Net Tag) (k : Tree) (aux : Nat) := do
  let .output a slot obj req := k | none
  guard (a == RecursiveCopyScope.lamCopy)
  let (false,atAux,order) ← PropagatedSocket.frontLayout a slot | none
  guard (atAux == aux)
  let f ← SourceSocketPins.request t g req
  let q : Request := ⟨f.caller,⟨f.uses.get order.first,f.uses.get order.second⟩⟩
  return (← identity t g obj,q)

def identityPins (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let (l,p) ← side t g k.1 0
  let (r,n) ← side t g k.2 1
  guard (l == r && p.caller == n.caller)
  let col (xs : List Mark) := xs.map fun m => (m,r.2)
  return ⟨p.caller,l.1,p.uses,⟨col n.uses.first,col n.uses.second⟩⟩

def pins (t : Term) (g : Net Tag) (k : Key) : Option Pins :=
  SourceSocketPins.pins t g k <|> subsetPins t g k <|> identityPins t g k

end S8S10.PortOrigin.CopiedSocketSources
