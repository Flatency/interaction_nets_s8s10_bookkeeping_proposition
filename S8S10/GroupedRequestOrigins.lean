import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.GroupedRequestOrigins

open Source (Addr)
open Development (Mark)

/-- A dynamic source origin with its unresolved groups of variable uses.
    Interpretations of a group can contain more than one marked source occurrence. -/
inductive History where
  | source (path : Addr)
  | copy (owner : History) (uses : List Addr) (object : History)
  deriving Repr, DecidableEq

structure Request where
  owner : History
  cut : Addr
  uses : Branches (List Addr)
  deriving Repr, DecidableEq

def Request.segment (q : Request) := q.uses.first ++ q.uses.second

/-- A child of the same binder tree narrows the previous use interval.
    An independent copying request adds a new substitution to the history. -/
def History.intervalBase (parent : History) (interval : List Addr) (object : History) : History :=
  match object with
  | .copy owner sites base =>
    if owner == parent && sites == interval then base else object
  | .source _ => object

abbrev Request.copyBase (q : Request) (object : History) : History :=
  History.intervalBase q.owner q.segment object

def Request.through (q : Request) (branch : Bool) (object : History) : History :=
  .copy q.owner (q.uses.get branch) (q.copyBase object)

private def expand (os : List Mark) (sites : List Addr) (objects : List Mark) : List Mark :=
  os.flatMap fun o => sites.flatMap fun path => objects.map (Lineage.inserted ⟨path,o.copies⟩)

/-- Proof-side interpretation. Every source use contributes its own original
    address and the call history of its binder when inserting an actual. -/
def History.marks : History → List Mark
  | .source p => [⟨p,[]⟩]
  | .copy owner uses object => expand owner.marks uses object.marks

theorem through_marks_single (q : Request) (branch : Bool) (ho : q.owner.marks = [owner])
    (hb : (q.copyBase object).marks = [base]) :
    (q.through branch object).marks =
      (q.uses.get branch).map (fun p => Lineage.inserted ⟨p,owner.copies⟩ base) := by
  simp [Request.through,History.marks,expand,ho,hb]
  induction q.uses.get branch with
  | nil => rfl
  | cons _ _ ih => simp [ih]

inductive Label where
  | syntax (object : History)
  | fork (q : Request)
  | front (q : Request) (anchor : Option (History × LamSide))
  deriving Repr, DecidableEq

def Label.request : Label → Option Request
  | .fork q | .front q _ => some q
  | .syntax _ => none

def Label.copied (q : Request) (branch : Bool) : Label → Label
  | .syntax h => .syntax (q.through branch h)
  | .fork inner => .fork {inner with owner := q.through branch inner.owner}
  | .front inner anchor => .front inner anchor

inductive Route where
  | copy (branch : Bool)
  | front (aux : Nat) (branches : Branches Bool)
  deriving DecidableEq, Repr

/-- Recover a newborn's role and branch order from the local RHS alone. -/
def route (rhs : Net Tag) (left : Bool) (obj : Tag) (slot : Nat) : Option Route := do
  let .pin k ← Readback.mate rhs (.port slot 0) | none
  let base := if left then 0 else obj.aux.length
  if (if left then k < 2 else k ≥ base) then
    let j := k - base
    guard (j < 2)
    return .copy (j == 1)
  let aux := if left then k-2 else k
  let branch : Nat → Option Bool := fun socket => do
    let .port copy s ← Readback.mate rhs (.port slot socket) | none
    guard (s == aux+1)
    let .pin old ← Readback.mate rhs (.port copy 0) | none
    guard (old == base || old == base+1)
    return old == base+1
  return .front aux ⟨← branch 1,← branch 2⟩

def spread (rhs : Net Tag) (left : Bool) (obj : Tag) (q : Request)
    (data : Option Label) (slot : Nat) : Option Label := do
  match ← route rhs left obj slot with
  | .copy b => return (← data).copied q b
  | .front aux bs =>
    let ordered := {q with uses := ⟨q.uses.get bs.first,q.uses.get bs.second⟩}
    let anchor := match obj,data with
      | .lam,some (.syntax m) => some (m, if aux == 0 then LamSide.binder else .body)
      | _,_ => none
    return .front ordered anchor

def localNewborn (a b : Tag) (p n : Option Label) (rhs : Net Tag) (slot : Nat) : Option Label := do
  if a == .eraPos || b == .eraNeg then none
  else if a == .dupPos || b == .dupNeg then
    let left := a == .dupPos
    let (moving,object,tag) := if left then (p,n,b) else (n,p,a)
    spread rhs left tag (← moving.bind Label.request) object slot
  else if a == .lapp then
    if slot == 0 then p else n
  else if slot == 0 && (a == .lam && (b == .frc || b == .nfrcNeg) || a == .nfrcPos) then
    if a == .lam then p else n
  else none

/-- Candidate local decision. General agreement with source-level observations
    is a separate semantic obligation. -/
def decision (a b : Tag) (p n : Option Label) : Option Bool := do
  if a == .dupPos && b == .dupNeg then
    let x ← p.bind Label.request
    let y ← n.bind Label.request
    return x.owner == y.owner && x.cut == y.cut
  else return false

end S8S10.PortOrigin.GroupedRequestOrigins
