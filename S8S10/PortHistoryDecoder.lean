import S8S10.PortHistory
import S8S10.CopiedGateFront

namespace S8S10.PortOrigin.PortHistoryDecoder

open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open PortHistory (Window Plan)
open GroupedResidualPins (commPort)
open GroupedSelfLive (src)

abbrev Atomic := Net Tag → Key → Option Window
/-- The inherited positive anchor, previous meeting, crossed side and
    current negative producer are available to the current-window reader. -/
abbrev Current := Net Tag → Tree → Key → Bool → Tree → Option Window

def port : Tree → Option Bool
  | .input _ => none
  | .output a s _ _ => commPort a s

private def start (atom : Atomic) (g : Net Tag) (p n : Tree) :=
  (atom g (p,n)).map (fun w => (p,Plan.start w))

/-- Follow the positive parent of each travelling COMM output. An unreadable
    earlier window fails the whole chain. There is no fuel or depth bound. -/
def spine (atom : Atomic) (now_ : Current) (g : Net Tag) : Tree → Tree → Option (Tree × Plan)
  | p@(.input _),n => start atom g p n
  | pos@(.output a slot p n),neg =>
    match commPort a slot with
    | none => start atom g pos neg
    | some b => do
      let (anchor,prior) ← spine atom now_ g p n
      return (anchor,.cross prior b (← now_ g anchor (p,n) b neg))

def decodeWith (atom : Atomic) (now_ : Current) : PortHistory.Decoder := fun g k =>
  (spine atom now_ g k.1 k.2).map Prod.snd

/-- A declarative reading. Every noninitial window is justified by a literal
    preceding positive COMM output; its positive and negative parents form
    the preceding meeting. The anchor stays fixed throughout. -/
inductive Reads (atom : Atomic) (now_ : Current) (g : Net Tag) : Key → Tree → Plan → Prop where
  | start {p n w} (root : port p = none) (read : atom g (p,n) = some w) :
      Reads atom now_ g (p,n) p (.start w)
  | cross {p n neg anchor prior w} (b : Bool) (earlier : Reads atom now_ g (p,n) anchor prior)
      (read : now_ g anchor (p,n) b neg = some w) :
      Reads atom now_ g (.output (actionOf .dupPos .dupNeg false) (2+b.toNat) p n,neg) anchor (.cross prior b w)

private theorem start_iff : start atom g p n = some (anchor,q) ↔
    ∃ w, atom g (p,n) = some w ∧ p = anchor ∧ q = .start w := by
  simp [start,eq_comm (a := q)]

theorem spine_iff : spine atom now_ g p n = some (anchor,q) ↔ Reads atom now_ g (p,n) anchor q := by
  constructor
  · intro hit
    induction p generalizing n anchor q with
    | input v =>
      obtain ⟨w,ls,rfl,rfl⟩ := start_iff.mp hit
      exact .start rfl ls
    | output a s p neg ih _ =>
      cases way : commPort a s with
      | none =>
        simp only [spine,way] at hit
        obtain ⟨w,ls,rfl,rfl⟩ := start_iff.mp hit
        exact .start way ls
      | some b =>
        simp only [spine,way] at hit
        obtain ⟨⟨anc,prior⟩,earlier,tail⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨w,cur,last_⟩ := Option.bind_eq_some_iff.mp tail
        cases last_
        obtain ⟨rfl,rfl⟩ := GroupedResidualPins.port_iff.mp way
        exact .cross b (ih earlier) cur
  · intro path
    generalize pair : (p,n) = k at path
    change spine atom now_ g (p,n).1 (p,n).2 = _
    rw [pair]
    clear pair
    induction path with
    | start root read =>
      rename_i x y w
      cases x with
      | input => exact start_iff.mpr ⟨w,read,rfl,rfl⟩
      | output a s l r =>
        simp only [spine,show commPort a s = none from root]
        exact start_iff.mpr ⟨w,read,rfl,rfl⟩
    | cross b earlier nowRead ih =>
      simp only [spine,GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩]
      rw [ih]
      simp [nowRead]

theorem decodeWith_iff : decodeWith atom now_ g k = some q ↔ ∃ anchor, Reads atom now_ g k anchor q := by
  cases k with
  | mk p n =>
    constructor
    · intro hit
      obtain ⟨⟨anchor,q'⟩,got,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨anchor,spine_iff.mp got⟩
    · rintro ⟨anchor,read⟩
      exact Option.map_eq_some_iff.mpr ⟨_,spine_iff.mpr read,rfl⟩

structure Crossing where
  action : Action
  slot : Nat
  prior : Key
  negative : Tree
  side : Bool

/-- Newest first, with the actual pre-COMM pair retained at every position. -/
def crossings : Tree → Tree → List Crossing
  | .input _,_ => []
  | .output a s p n,neg => match commPort a s with
    | none => []
    | some b => ⟨a,s,(p,n),neg,b⟩ :: crossings p n

def columns : Plan → List Bool
  | .start _ => []
  | .cross prior b _ => b :: columns prior

theorem Crossing.wiring {c : Crossing} (found : commPort c.action c.slot = some c.side) :
    ∃ rhs, nativeRhs (c.action.pairing.getD false) c.action.positive c.action.negative = some rhs ∧
      rhs.nodes.lookup c.slot = some .dupPos ∧ Readback.mate rhs (.port c.slot 0) = some (.pin (2+c.side.toNat)) ∧
      (∀ i : Bool, Readback.mate rhs (.port c.slot (1+i.toNat)) = some (.port i.toNat (1+c.side.toNat))) ∧
      PropagatedSocket.frontLayout c.action c.slot = some (true,c.side.toNat,⟨false,true⟩) :=
  GroupedResidualPins.wiring found

/-- Recover exactly the selected columns of the plan. Each listed event
    separately satisfies the physical RHS incidence theorem above. -/
theorem all_crossings (hit : decodeWith atom now_ g k = some q) :
    (crossings k.1 k.2).map Crossing.side = columns q ∧
    ∀ c ∈ crossings k.1 k.2, commPort c.action c.slot = some c.side := by
  obtain ⟨_,path⟩ := decodeWith_iff.mp hit
  clear hit
  induction path with
  | start root read =>
    rename_i x y w
    cases x with
    | input => simp [crossings,columns]
    | output a s l r => simp [crossings,show commPort a s = none from root,columns]
  | cross b earlier read ih =>
    have hit : commPort (actionOf .dupPos .dupNeg false) (2+b.toNat) = some b := GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩
    simp only [crossings,hit,List.map_cons,columns]
    exact ⟨congrArg (b :: ·) ih.1,fun c hc => by rcases List.mem_cons.mp hc with rfl|mem; exact hit; exact ih.2 _ mem⟩

/-- A binder is either paired with an operand window or with a lambda-body
    window. Success of either reader excludes the other on the same pair. -/
def window : Atomic := fun g k =>
  ((GateOperandFront.decode g k).map Window.operand).orElse (fun _ => (GroupedLambdaSockets.fromKey g k).map Window.body)

theorem operand_window (hit : GateOperandFront.decode g k = some tickets) : window g k = some (.operand tickets) := by
  simp [window,hit]

theorem body_window (hit : GroupedLambdaSockets.fromKey g k = some tickets) : window g k = some (.body tickets) := by
  cases dec : GateOperandFront.decode g k with
  | none => simp [window,dec,hit]
  | some other => simp [(GateOperandFront.excludes dec (.var 0) false).2.1] at hit

def current : Current := fun g anchor _ _ neg => window g (anchor,neg)
def decode : PortHistory.Decoder := decodeWith window current

/-- The oldest positive producer, before any COMM in this chain. -/
def anchor : Tree → Tree
  | p@(.input _) => p
  | p@(.output a s l _) => if (commPort a s).isSome then anchor l else p

/-- Every negative endpoint, including the endpoint of the atomic meeting.
    The list is ordered from the current meeting back to the first. -/
def negatives : Tree → Tree → List Tree
  | .input _,n => [n]
  | .output a s p n,other =>
    if (commPort a s).isSome then other :: negatives p n else [other]

theorem Reads.anchor_eq (read : Reads atom now_ g k root q) : root = anchor k.1 := by
  induction read with
  | @start p n w off hit =>
    cases p with
    | input => rfl
    | output a s l r => simp [anchor,show commPort a s = none from off]
  | cross b _ _ ih => simpa only [anchor,GroupedResidualPins.port_iff.mpr ⟨rfl,rfl⟩,Option.isSome_some,↓reduceIte] using ih

theorem start_body (off : port k.1 = none) (hit : GroupedLambdaSockets.fromKey g k = some tickets) :
    decode g k = some (.start (.body tickets)) := by
  cases k
  exact decodeWith_iff.mpr ⟨_,.start off (body_window hit)⟩

/-- Exact domain of the native reader at arbitrary depth. Every negative
    endpoint, including ones hidden by later COMM outputs, must have a
    readable body or operand window against the same original binder. -/
theorem domain {g : Net Tag} {k : Key} :
    (decode g k).isSome = true ↔ ∀ n ∈ negatives k.1 k.2, (window g (anchor k.1,n)).isSome = true := by
  have go (p n : Tree) : (∃ q, Reads window current g (p,n) (anchor p) q) ↔
      ∀ x ∈ negatives p n, (window g (anchor p,x)).isSome = true := by
    induction p generalizing n with
    | input v =>
      change _ ↔ ∀ x ∈ [n], (window g (.input v,x)).isSome = true
      simp only [List.mem_singleton,forall_eq]
      constructor
      · rintro ⟨_,r⟩
        cases r with | start off hit => exact Option.isSome_iff_exists.mpr ⟨_,hit⟩
      · intro present
        obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp present
        exact ⟨_,.start rfl hit⟩
    | output a s l r ih _ =>
      cases route : commPort a s with
      | none =>
        simp only [negatives,anchor,route,Option.isSome_none,Bool.false_eq_true,↓reduceIte,List.mem_singleton,forall_eq]
        constructor
        · rintro ⟨q,reads⟩
          have got := spine_iff.mpr reads
          simp only [spine,route] at got
          obtain ⟨w,hit,_,_⟩ := start_iff.mp got
          exact Option.isSome_iff_exists.mpr ⟨_,hit⟩
        · intro ready
          obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ready
          exact ⟨_,.start route hit⟩
      | some b =>
        obtain ⟨rfl,rfl⟩ := GroupedResidualPins.port_iff.mp route
        simp only [negatives,anchor,route,Option.isSome_some,↓reduceIte,List.forall_mem_cons]
        constructor
        · rintro ⟨q,reads⟩
          have got := spine_iff.mpr reads
          simp only [spine,route] at got
          obtain ⟨⟨base,plan⟩,prior,tail⟩ := Option.bind_eq_some_iff.mp got
          obtain ⟨w,cur,last_⟩ := Option.bind_eq_some_iff.mp tail
          cases last_
          exact ⟨Option.isSome_iff_exists.mpr ⟨_,cur⟩,(ih r).mp ⟨plan,spine_iff.mp prior⟩⟩
        · rintro ⟨current_,older⟩
          obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp current_
          obtain ⟨plan,earlier⟩ := (ih r).mpr older
          exact ⟨_,.cross b earlier hit⟩
  rw [← go]
  constructor
  · intro hit
    obtain ⟨q,read⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨root,dec⟩ := decodeWith_iff.mp read
    exact ⟨q,dec.anchor_eq ▸ dec⟩
  · rintro ⟨q,dec⟩
    exact Option.isSome_iff_exists.mpr ⟨q,decodeWith_iff.mpr ⟨_,dec⟩⟩

private theorem gate_start (hit : GateOperandFront.decode g k = some tickets) :
    Reads window current g k k.1 (.start (.operand tickets)) := by
  obtain ⟨d,geo,_⟩ := GateOperandFront.decode_iff.mp hit
  obtain ⟨⟨p,n,top⟩,_⟩ := (GateOperandFront.geometry_iff.mp geo).1
  cases k with | mk left right =>
    change left = _ at top
    exact .start (by change port left = none; rw [top]; rfl) (operand_window hit)

theorem gate (hit : GateOperandFront.decode g k = some tickets) :
    decode g k = some (.start (.operand tickets)) :=
  decodeWith_iff.mpr ⟨_,gate_start hit⟩

theorem child (hit : GateChildOrigin.decode g k = some (side,tickets)) :
    decode g k = some (.cross (.start (.operand tickets)) side (.body (GateChildOrigin.twins tickets))) := by
  obtain ⟨s,rfl,rfl,prev,next⟩ := GateChildOrigin.factors hit
  exact decodeWith_iff.mpr ⟨_,.cross s.side (gate_start prev) (body_window next)⟩

theorem copied (hit : CopiedGateFront.decode g k = some (side,old,now_)) :
    decode g k = some (.cross (.start (.operand old)) side (.operand now_)) := by
  obtain ⟨d,geo,id_,prev,next⟩ := CopiedGateFront.factors hit
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj id_ |>.imp id (fun h => Prod.mk.inj h)
  obtain ⟨rfl,_,_⟩ := CopiedGateFront.geometry_iff.mp geo
  exact decodeWith_iff.mpr ⟨_,.cross d.site.side (gate_start prev) (operand_window next)⟩

theorem at_producer (A : Placement) (marks : BodyPlacementAudit.expected A = true) :
    decode (compileRoot A src) BodyPlacementGap.producer = some (.start (.operand GateOperandFront.exampleTickets)) :=
  gate (GateOperandFront.at_producer A marks)

theorem at_child (A : Placement) (marks : BodyPlacementAudit.expected A = true) :
    decode (compileRoot A src) GateOperandSchedules.child =
      some (.cross (.start (.operand GateOperandSource.tickets)) false (.body (GateChildOrigin.twins GateOperandSource.tickets))) :=
  child (GateChildOrigin.at_child A marks)

theorem at_copied (marks : BodyPlacementAudit.expected A = true) (body : A GateOperandPlacements.argumentBody = false) (b : Bool) :
    decode (compileRoot A src) (GateOperandPlacements.copiedGate b) =
      some (.cross (.start (.operand GateOperandFront.exampleTickets)) b (.operand (CopiedGateFront.current b))) :=
  copied (CopiedGateFront.at_key marks body b)

end S8S10.PortOrigin.PortHistoryDecoder
