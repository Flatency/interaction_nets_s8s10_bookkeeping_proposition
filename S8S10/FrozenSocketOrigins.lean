import S8S10.FamilyWitnessReference

namespace S8S10.PortOrigin.FrozenSocketOrigins

open Source (Addr)
open Development (Mark)
open SocketCausality (Tree)
open GroupedRequestOrigins (History Request route)
open CopyScopeHistory (Pins)
open ProducerBindingTransport (Key)

/-- A syntax occurrence or a lexical splitter. A travelling fan retains
    its own request and the object socket where its principal was born. -/
inductive Object where
  | node (tag : Tag) (where_ : History)
  | splitter (fork : Request)
  deriving Repr

inductive Origin where
  | object (val : Object)
  | front (val : Object) (aux : Nat) (moving : Request)
  deriving Repr

def Origin.request : Origin → Option Request
  | .object (.splitter q) | .front _ _ q => some q
  | _ => none

def ordered (q : Request) (bs : Branches Bool) : Request :=
  {q with uses := ⟨q.uses.get bs.first,q.uses.get bs.second⟩}

def Object.copied (q : Request) (side : Bool) : Object → Object
  | .node tag h => .node tag (q.through side h)
  | .splitter f => .splitter {f with owner := q.through side f.owner}

/-- Interpret only duplication patches with a known passive object. For a
    copy, verify both auxiliary routes. For a travelling output, use the
    old object socket and ordered fan arms read from the native RHS. -/
def birth (a : Action) (slot : Nat) (l r : Origin) : Option Origin := do
  let left := a.positive == .dupPos
  guard (left || a.negative == .dupNeg)
  let objTag := if left then a.negative else a.positive
  let q ← (if left then l else r).request
  let .object obj := if left then r else l | none
  let rhs ← nativeRhs (a.pairing.getD false) a.positive a.negative
  match ← route rhs left objTag slot with
  | .copy b =>
    guard (CopiedSocketSources.backward rhs left objTag slot 0 b == some 0 &&
      CopiedSocketSources.backward rhs left objTag slot 1 b == some 1)
    return .object (obj.copied q b)
  | .front aux bs => return .front obj aux (ordered q bs)

/-- The four outputs of the actual LAPP/negative-fan patch. The principal
    and auxiliary sockets fix the left/right order even for a request
    whose binder itself has been copied. -/
theorem lapp_outputs (h : History) (r : Origin) (q : Request) (atFan : r.request = some q) :
    let f := fun i => birth (actionOf .lapp .dupNeg false) i (.object (.node .lapp h)) r
    f 0 = some (.object (.node .lapp (q.through false h))) ∧
    f 1 = some (.object (.node .lapp (q.through true h))) ∧
    f 2 = some (.front (.node .lapp h) 0 q) ∧
    f 3 = some (.front (.node .lapp h) 1 q) := by
  change _ ∧ _ ∧ _ ∧ _
  have left : ((actionOf .lapp .dupNeg false).positive == Tag.dupPos) = false := by decide
  cases q with
  | mk owner segment uses =>
    cases uses with
    | mk x y =>
      simp only [birth,left,Bool.false_eq_true,↓reduceIte,atFan]
      exact ⟨rfl,rfl,rfl,rfl⟩

def locate (g : Net Tag) : Tree → Option Origin
  | .input obj => do
    let (_,tag) ← SocketCausality.resolve g obj
    match obj with
    | .lambda p => do guard (tag == .lam); return .object (.node tag (.source p))
    | .application p => do guard (tag == .lapp || tag == .app); return .object (.node tag (.source p))
    | .fork _ cut => do
      guard (tag == .dupNeg)
      let q ← SubdividedSourcePorts.original g (.input obj)
      return .object (.splitter ⟨.source q.owner,cut,q.sides⟩)
  | .output a slot l r => do birth a slot (← locate g l) (← locate g r)

def reqMarks (q : Request) : Option SourceSocketPins.Request := do
  let [owner] := q.owner.marks | none
  let arm (b : Bool) := (q.uses.get b).map fun v => (⟨v,owner.copies⟩ : Mark)
  return ⟨owner,⟨arm false,arm true⟩⟩

private def product (uses leaves : List Mark) := uses.flatMap fun u => leaves.map (u,·)

/-- A lambda binder auxiliary facing a lexical splitter. Interpret the
    two axes separately in a marked beta window, even when both lambdas
    have the same source address. -/
def binderFork (pos neg : Origin) : Option Pins := do
  let .front (.node .lam obj) 0 left := pos | none
  let .object (.splitter right) := neg | none
  let row ← reqMarks left
  let col ← reqMarks right
  guard (obj.marks == [col.caller])
  let all := row.uses.first ++ row.uses.second
  return ⟨row.caller,col.caller,row.uses,⟨product all col.uses.first,product all col.uses.second⟩⟩

/-- The binder end of a variable wire is supplied by a lambda binder
    socket or by an actual branch of its lexical splitter. -/
def boundEnd (t : Term) : Object → Nat → Option (Mark × List Mark)
  | .node .lam h,0 => do
    let [binder] := h.marks | none
    return (binder,(Source.usesOf t binder.origin).map fun u => ⟨u,binder.copies⟩)
  | .splitter q,aux => do
    guard (aux < 2)
    let f ← reqMarks q
    return (f.caller,f.uses.get (aux == 1))
  | _,_ => none

/-- Enumerate all original variables below the socket, carrying the
    object's copy history. The window will check the proposed binder
    separately, in the source just before contraction. -/
def variableEnd (t : Term) : Object → Nat → Option (List Mark)
  | .node tag h,aux => do
    let [obj] := h.marks | none
    let child : Addr ← match tag,aux with
      | .lam,1 => some [.body]
      | .app,0 | .lapp,0 => some [.arg]
      | .app,1 => some []
      | .lapp,1 => some [.fn]
      | _,_ => none
    let root := obj.origin ++ child
    guard ((Source.subtermAt t root).isSome)
    let vars := (FiniteSourceHistory.addresses (FiniteSourceHistory.initial t)).filter fun v =>
      root.isPrefixOf v && (Source.subtermAt t v).any (fun | .var _ => true | _ => false)
    return vars.map fun v => ⟨v,obj.copies⟩
  | _,_ => none

def matched (t : Term) (pos neg : Origin) : Option Pins := do
  let .front a i p := pos | none
  let .front b j n := neg | none
  let row ← reqMarks p
  let col ← reqMarks n
  guard (row.caller == col.caller)
  let (binder,bound) ← boundEnd t a i
  let vars ← variableEnd t b j
  guard (!vars.isEmpty && bound == vars)
  return ⟨row.caller,binder,row.uses,⟨product col.uses.first vars,product col.uses.second vars⟩⟩

def inferred (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let p ← locate g k.1
  let n ← locate g k.2
  binderFork p n <|> matched t p n

def pins (t : Term) (g : Net Tag) (k : Key) : Option Pins :=
  CopiedSocketSources.pins t g k <|> inferred t g k

end S8S10.PortOrigin.FrozenSocketOrigins
