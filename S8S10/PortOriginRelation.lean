import S8S10.PortOriginDevelopment
import S8S10.Machine
import S8S10.Readback

namespace S8S10.PortOrigin

/-- Locations in the input graph, recovered by walking the actual compiled tree.
    A variable occupies its parent's syntax socket, even when a DUP tree lies
    between this socket and its lexical binder. -/
inductive Location where
  | variable (sink : Endpoint)
  | lambda (node : Nat)
  | application (node : Nat)
  deriving DecidableEq

def syntaxLocations (g : Net Tag) (path : List Branch) (sink : Endpoint) :
    Term → List (Location × List Branch)
  | .var _ => [(.variable sink, path)]
  | .lam body =>
    match Readback.mate g sink with
    | some (.port node 0) =>
      if g.nodes.lookup node == some .lam then
        (.lambda node, path) :: syntaxLocations g (path ++ [.body]) (.port node 2) body
      else []
    | _ => []
  | .app fn arg =>
    match Readback.mate g sink with
    | some (.port node inlet) =>
      let tag := g.nodes.lookup node
      if (tag == some .lapp && inlet == 0) || (tag == some .app && inlet == 2) then
        (.application node, path) :: (syntaxLocations g (path ++ [.fn])
          (.port node (if inlet == 0 then 2 else 0)) fn ++
          syntaxLocations g (path ++ [.arg]) (.port node 1) arg)
      else []
    | _ => []

inductive RequestLeaf where
  | output (pin : Nat)
  | useSite (path : List Branch)
  deriving DecidableEq, Repr

inductive LamSide where
  | binder | body
  deriving DecidableEq, Repr

/-- The lambda at which the front was born, the socket it came from, and the
    source use (or external output) that requested this particular copy. -/
structure AuxOrigin where
  lambda : List Branch
  side : LamSide
  leaf : RequestLeaf
  deriving DecidableEq, Repr

/-- Search backwards until the current cell first appears. Returning the older
    frames also lets us check that the two parents came from the input graph. -/
private def birth (node : Nat) : List Frame → Option (Frame × List Frame)
  | [] => none
  | f :: older =>
    if (f.before.nodes.lookup node).isSome then birth node older else some (f, older)

/-- Partial decoder for these examples: a fan half-port from a direct copy of
    an input lambda by an input binary request. It inspects *past* copy steps
    and the input wires. No fan/fan decision is an argument. -/
def auxOrigin (input : Net Tag) (root : Endpoint) (term : Term) (meeting : RefState)
    (port : Endpoint) : Option AuxOrigin := do
  let .port node slot := port | none
  guard ((meeting.net.nodes.lookup node == some .dupPos ||
    meeting.net.nodes.lookup node == some .dupNeg) && (slot == 1 || slot == 2))
  let (f, older) ← birth node meeting.past
  guard (f.action.positive == .lam && f.action.negative == .dupNeg)
  let lam := f.positiveId
  let request := f.negativeId
  guard (input.nodes.lookup lam == some .lam && input.nodes.lookup request == some .dupNeg)
  guard (older.all fun h =>
    h.before.nodes.lookup lam == some .lam && h.before.nodes.lookup request == some .dupNeg)
  let patch ← nativeRhs false .lam .dupNeg
  guard (f.before.nextId ≤ node)
  let front := node - f.before.nextId
  -- A newborn front's principal attaches to an old LAM auxiliary. Its branch
  -- attaches to the corresponding auxiliary of one particular newborn LAM.
  let .pin oldLamAux ← Readback.mate patch (.port front 0) | none
  let side ← match oldLamAux with
    | 0 => some LamSide.binder
    | 1 => some LamSide.body
    | _ => none
  let .port copy lamSlot ← Readback.mate patch (.port front slot) | none
  guard (patch.nodes.lookup copy == some .lam && lamSlot == oldLamAux+1)
  let .pin requestPin ← Readback.mate patch (.port copy 0) | none
  guard (requestPin == 2 || requestPin == 3)
  let sink ← Readback.mate input (.port request (requestPin-1))
  -- The request's input branch and the newborn front's slot have names even
  -- when subsequent interactions replace the wire at either socket.
  let locations := syntaxLocations input [] root term
  let lamPath ← locations.lookup (.lambda lam)
  let leaf ← match sink with
    | .pin k => some (.output k)
    | .port .. => (locations.lookup (.variable sink)).map RequestLeaf.useSite
  return ⟨lamPath, side, leaf⟩

/-- Two ordered auxiliary slots. False denotes slot 1, true denotes slot 2. -/
structure Branches (α : Type) where
  first : α
  second : α
  deriving Repr, DecidableEq

def Branches.get (s : Branches α) (i : Bool) : α := if i then s.second else s.first

structure Origins where
  pos : Branches AuxOrigin
  neg : Branches AuxOrigin
  deriving Repr, DecidableEq

/-- Identify a principal meeting, then trace each of its four named *slots*
    through the birth frame. It need not still face its original neighbour. -/
def decode (input : Net Tag) (root : Endpoint) (term : Term) (r : RefState)
    (pos neg : Nat) : Option Origins := do
  guard (r.net.nodes.lookup pos == some .dupPos && r.net.nodes.lookup neg == some .dupNeg)
  guard (Readback.mate r.net (.port pos 0) == some (.port neg 0))
  let read := fun n k => auxOrigin input root term r (.port n k)
  return ⟨⟨← read pos 1, ← read pos 2⟩, ⟨← read neg 1, ← read neg 2⟩⟩

/-- A state may gain a frame while the two halves of this redex are waiting.
    Its source identity then survives arbitrary changes to their neighbours. -/
theorem decode_waiting {input root term} (r : RefState) (next : Net Tag) (frame : Frame)
    (p n : Nat) (before : frame.before = r.net)
    (hp : r.net.nodes.lookup p = some .dupPos) (hn : r.net.nodes.lookup n = some .dupNeg)
    (hp' : next.nodes.lookup p = some .dupPos) (hn' : next.nodes.lookup n = some .dupNeg)
    (sameWire : Readback.mate next (.port p 0) = Readback.mate r.net (.port p 0)) :
    decode input root term ⟨next, frame :: r.past⟩ p n = decode input root term r p n := by
  simp only [decode, auxOrigin, birth, before, hp, hn, hp', hn', sameWire,
    Option.isSome_some, if_true]

/-- This fragment covers a root copied to named output pins and a lambda
    supplied as the argument of a source redex. The requesting variable must
    actually be bound by that redex's function. The result specifies an input
    redex to develop, or an external copy already distinguished by its pin. -/
private def sourceRequest (t : Term) (o : AuxOrigin) : Option (Nat ⊕ Source.Addr) := do
  let some (.lam body) := Source.subtermAt t o.lambda | none
  if o.side == .body then
    let .var _ := body | none
  match o.leaf with
  | .output pin =>
    guard o.lambda.isEmpty
    return .inl pin
  | .useSite site =>
    let redex := o.lambda.dropLast
    guard (o.lambda == redex ++ [.arg])
    let binder ← Source.binderAt t site
    guard (binder == redex ++ [.fn])
    return .inr redex

/-- A path in the developed syntax. A passive output pin names a separate
    syntax tree, so equal paths in distinct outputs have different binders. -/
structure Address where
  output : Option Nat
  path : Source.Addr
  deriving Repr, DecidableEq

structure Observation where
  developed : Term
  binders : Branches (List Address)
  variables : Branches (List Address)
  deriving Repr, DecidableEq

/-- A residual belongs to this half-port precisely when it descends from the
    original lambda socket and passed through the use that requested the copy.
    For an external request, the output component records the copy choice. -/
def ComesFrom (o : AuxOrigin) (pin : Option Nat) (row : Development.Row) : Prop :=
  row.origin = (match o.side with
    | .binder => o.lambda
    | .body => o.lambda ++ [.body]) ∧
  match o.leaf with
  | .output k => pin = some k
  | .useSite use => use ∈ row.copies

instance (o : AuxOrigin) (pin : Option Nat) (row : Development.Row) :
    Decidable (ComesFrom o pin row) := by
  unfold ComesFrom
  cases o.leaf <;> infer_instance

def residuals (components : List (Option Nat)) (rows : List Development.Row)
    (o : AuxOrigin) : List Address :=
  components.flatMap fun pin => (rows.filter (fun row => decide (ComesFrom o pin row))).map
    (fun row => ⟨pin, row.atPath⟩)

theorem mem_residuals {a : Address} :
    a ∈ residuals components rows o ↔ a.output ∈ components ∧
      ∃ row ∈ rows, ComesFrom o a.output row ∧ row.atPath = a.path := by
  cases a with
  | mk pin path =>
    simp [residuals, List.mem_flatMap, and_assoc]
    constructor
    · rintro ⟨_, hp, row, hr, src, rfl, loc⟩
      exact ⟨hp, row, hr, src, loc⟩
    · rintro ⟨hp, row, hr, src, loc⟩
      exact ⟨pin, hp, row, hr, src, rfl, loc⟩

/-- A joint observation for the four origins. Its only inputs are the source
    term and port provenance. The redexes to develop are inferred from the
    request leaves; a caller cannot supply a binding table or a patch choice. -/
def observe (source : Term) (origins : Origins) : Option Observation := do
  let ⟨⟨p,q⟩, ⟨s,t⟩⟩ := origins
  guard (p.side == .binder && q.side == .binder && s.side == .body && t.side == .body)
  let requests ← [p,q,s,t].mapM (sourceRequest source)
  let pins := (requests.filterMap Sum.getLeft?).eraseDups
  let cuts := (requests.filterMap Sum.getRight?).eraseDups
  let components := if pins.isEmpty then [none] else pins.map some
  let rows := Development.rows source cuts
  let ports := residuals components rows
  return ⟨(Development.run source cuts).erase, ⟨ports p, ports q⟩, ⟨ports s, ports t⟩⟩

/-- The binding relation keeps the actual variable and binder address of each
    witness at an ordered pair of ports. Zero witnesses and an unsupported
    origin are distinguishable in the physical interface below. -/
def Observation.witnesses (v : Observation) (i j : Bool) : List (Address × Address) :=
  (v.variables.get j).filterMap fun occ => do
    let owner ← Source.binderAt v.developed occ.path
    let binder := Address.mk occ.output owner
    guard ((v.binders.get i).contains binder)
    return (occ, binder)

theorem Observation.mem_witnesses {v : Observation} {i j : Bool} {occ binder : Address} :
    (occ, binder) ∈ v.witnesses i j ↔
    occ ∈ v.variables.get j ∧ binder ∈ v.binders.get i ∧
    occ.output = binder.output ∧ Source.binderAt v.developed occ.path = some binder.path := by
  unfold witnesses
  constructor
  · intro h
    obtain ⟨x, hx, value⟩ := List.mem_filterMap.mp h
    cases hb : Source.binderAt v.developed x.path with
    | none => simp [hb] at value
    | some path =>
      by_cases mem : (⟨x.output, path⟩ : Address) ∈ v.binders.get i
      · simp [hb, mem, guard] at value
        obtain ⟨rfl, rfl⟩ := value
        exact ⟨hx, mem, rfl, hb⟩
      · simp [hb, mem, guard] at value
        contradiction
  · rintro ⟨occMem, binderMem, out, owner⟩
    apply List.mem_filterMap.mpr
    refine ⟨occ, occMem, ?_⟩
    cases binder
    simp_all [guard]

def cutObservation (input : Net Tag) (root : Endpoint) (term : Term) (r : RefState)
    (pos neg : Nat) : Option Observation :=
  (decode input root term r pos neg).bind (observe term)

def cutWitnesses (cut : Option Observation) (i j : Bool) : Option (List (Address × Address)) :=
  cut.map (fun v => v.witnesses i j)

def HasBinding (cut : Option Observation) (i j : Bool) : Prop :=
  (cutWitnesses cut i j).any (fun witnesses => !witnesses.isEmpty) = true

end S8S10.PortOrigin
