import S8S10.PortOriginQualified
import S8S10.PortOriginPatch

namespace S8S10.PortOrigin.Lineage
open Development (Mark Row)
open Source (Addr)

/-- The observation population is supplied by an independent source reduction. -/
structure Input where
  source : Term
  root : Endpoint
  net : Net Tag
  rows : List Row

structure Request where
  binder : Mark
  uses : Branches Addr
  deriving Repr, DecidableEq

def Request.branch (q : Request) (i : Bool) : Mark := ⟨q.uses.get i, q.binder.copies⟩

structure Port where
  target : Mark
  side : LamSide
  request : Mark
  deriving Repr, DecidableEq

inductive Label where
  | syntax (m : Mark)
  | fork (q : Request)
  | front (q : Request) (anchor : Option (Mark × LamSide))
  deriving Repr, DecidableEq

abbrev Labels := List (Nat × Label)

def Label.request : Label → Option Request
  | .fork q | .front q _ => some q
  | .syntax _ => none

private def inputLabel (I : Input) (locations : List (Location × Addr)) (n : Nat) (tag : Tag) :
    Option Label := do
  let locate := fun l => locations.lookup l
  match tag with
  | .lam => (locate (.lambda n)).map fun a => Label.syntax ⟨a, []⟩
  | .app | .lapp => (locate (.application n)).map fun a => Label.syntax ⟨a, []⟩
  | .dupNeg =>
    let .port owner 1 ← Readback.mate I.net (.port n 0) | none
    let addr ← locate (.lambda owner)
    let leaf : Nat → Option Addr := fun slot => do
      let sink ← Readback.mate I.net (.port n slot)
      let use ← locate (.variable sink)
      guard (Source.binderAt I.source use == some addr)
      return use
    return .fork ⟨⟨addr, []⟩, ⟨← leaf 1, ← leaf 2⟩⟩
  | _ => none

def inputLabels (I : Input) : Labels :=
  let locations := syntaxLocations I.net [] I.root I.source
  I.net.nodes.filterMap fun (n, tag) => (inputLabel I locations n tag).map (n, ·)

/-- The variable occurrence that received an actual contributes its own copy
    ancestry, then its original address, before the actual's existing marks.
    This is the order used by marked capture-avoiding substitution. -/
def inserted (use obj : Mark) : Mark :=
  ⟨obj.origin, use.copies ++ [use.origin] ++ obj.copies⟩

def copied (use : Mark) : Label → Label
  | .syntax m => .syntax (inserted use m)
  | .fork q => .fork {q with binder := inserted use q.binder}
  | .front q anchor => .front q anchor

/-- Decode each newborn cell from the real spread RHS. An old request socket
    selects a copy; an old object socket selects a propagated front. -/
def spreadLabel (rhs : Net Tag) (left : Bool) (obj : Tag) (q : Request)
    (data : Option Label) (cell : Nat) : Option Label := do
  let .pin k ← Readback.mate rhs (.port cell 0) | none
  let isCopy := if left then k < 2 else k ≥ obj.aux.length
  if isCopy then
    let index := if left then k else k - obj.aux.length
    guard (index < 2)
    return copied (q.branch (index == 1)) (← data)
  let aux := if left then k - 2 else k
  -- Follow a front auxiliary through the middle wire and back from the copied
  -- object's principal to the requesting branch. This also reads its ordering.
  let leaf : Nat → Option Addr := fun slot => do
    let .port copy objSlot ← Readback.mate rhs (.port cell slot) | none
    guard (objSlot == aux + 1)
    let .pin old ← Readback.mate rhs (.port copy 0) | none
    let base := if left then 0 else obj.aux.length
    guard (old == base || old == base + 1)
    return q.uses.get (old == base + 1)
  let ordered : Request := {q with uses := ⟨← leaf 1, ← leaf 2⟩}
  let anchor := match obj, data with
    | .lam, some (.syntax m) => some (m, if aux == 0 then LamSide.binder else .body)
    | _, _ => none
  return .front ordered anchor

def newborn (book : Labels) (f : Frame) (patch : Net Tag) (n : Nat) :
    Option Label := do
  let a := f.action.positive
  let b := f.action.negative
  if a == .eraPos || b == .eraNeg then none
  else if a == .dupPos || b == .dupNeg then
    let left := a == .dupPos
    let (moving, obj, tag) := if left then (f.positiveId, f.negativeId, b)
                              else (f.negativeId, f.positiveId, a)
    let q ← (book.lookup moving).bind Label.request
    spreadLabel patch left tag q (book.lookup obj) n
  else if a == .lapp then
    book.lookup (if n == 0 then f.positiveId else f.negativeId)
  else if n == 0 && (a == .lam && (b == .frc || b == .nfrcNeg) || a == .nfrcPos) then
    book.lookup (if a == .lam then f.positiveId else f.negativeId)
  else none

def bornLabels (book : Labels) (f : Frame) (patch : Net Tag) : Labels :=
  patch.nodes.filterMap fun (n, _) =>
    (newborn book f patch n).map fun label => (f.before.nextId + n, label)

def transport (book : Labels) (f : Frame) : Labels :=
  let rest := book.filter fun (n,_) => n != f.positiveId && n != f.negativeId
  match nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative with
  | none => rest
  | some patch => bornLabels book f patch ++ rest

def history (I : Input) : List Frame → Labels
  | [] => inputLabels I
  | f :: fs => transport (history I fs) f

structure State where
  ref : RefState

instance : Inhabited State := ⟨⟨⟨default, []⟩⟩⟩

def atPort (I : Input) (s : State) (node : Nat) (branch : Bool) : Option Port := do
  let .front q (some (target, side)) ← (history I s.ref.past).lookup node | none
  let tag := if side == .binder then Tag.dupPos else Tag.dupNeg
  guard (s.ref.net.nodes.lookup node == some tag)
  return ⟨target, side, q.branch branch⟩

/-- A cell is supported when both choices select the same real source residual.
    Test all four cells against the two actual patches, requiring a unique fit. -/
def compatible (rows : List Row) (p n : Request) (i j : Bool) : Bool :=
  rows.any fun row => Qualified.matchesUse (p.branch i) row && Qualified.matchesUse (n.branch j) row

def fits (rows : List Row) (p n : Request) (choice : Bool) : Bool :=
  [false,true].all fun i => [false,true].all fun j =>
    compatible rows p n i j == Patch.supports choice i j

def uniqueChoice (rows : List Row) (p n : Request) : Option Bool :=
  match fits rows p n true, fits rows p n false with
  | true, false => some true
  | false, true => some false
  | _, _ => none

theorem uniqueChoice_spec {rows p n c} (h : uniqueChoice rows p n = some c) :
    fits rows p n c = true ∧ fits rows p n (!c) = false := by
  unfold uniqueChoice at h
  cases ha : fits rows p n true <;> cases hc : fits rows p n false <;>
    simp_all

def requestsAt (I : Input) (r : RefState) (p n : Nat) : Option (Request × Request) := do
  let labels := history I r.past
  let pos ← (labels.lookup p).bind Label.request
  let neg ← (labels.lookup n).bind Label.request
  return (pos, neg)

def answer (I : Input) (r : RefState) (p n : Nat) : Option Bool := do
  let (pos, neg) ← requestsAt I r p n
  uniqueChoice I.rows pos neg

theorem answer_spec (h : answer I r p n = some c) :
    ∃ pos neg, requestsAt I r p n = some (pos, neg) ∧
      fits I.rows pos neg c = true ∧ fits I.rows pos neg (!c) = false := by
  obtain ⟨⟨pos, neg⟩, found, hit⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨pos, neg, found, uniqueChoice_spec hit⟩

/-- Total extension demanded by RefStep. Replay rejects an unresolved fan
    before stepping, so this default cannot justify a fan event on a proven run. -/
def oracle (I : Input) : Oracle := fun r p n => (answer I r p n).getD false

private instance (g : Net Tag) (p n : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

def Justified (I : Input) (r u : RefState) : Prop :=
  RefStep (oracle I) r u ∧ ∃ f, u.past = f :: r.past ∧
    (f.action.positive = .dupPos → f.action.negative = .dupNeg →
      answer I r f.positiveId f.negativeId = some (oracle I r f.positiveId f.negativeId))

private def one (I : Input) (r : RefState) (p n : Nat) :
    Option {u // Justified I r u} := do
  let a ← r.net.nodes.lookup p
  let b ← r.net.nodes.lookup n
  if ha : ActiveAt nativeSignature r.net p n a b then
    if hg : a = .dupPos ∧ b = .dupNeg ∧ (answer I r p n).isNone = true then none else
    match hr : nativeRhs (oracle I r p n) a b with
    | none => none
    | some rhs =>
      let frame := frameOf (oracle I) r p n a b
      return ⟨_, ⟨⟨_, RefFire.fire ha hr⟩, frame, rfl, by
        intro hp hn
        change answer I r p n = some ((answer I r p n).getD false)
        cases hv : answer I r p n with
        | some v => rfl
        | none => exact False.elim (hg ⟨hp, hn, by simp [hv]⟩)⟩⟩
  else none

private def walk (I : Input) : (r : RefState) → (ms : List (Nat × Nat)) →
    Option {u // Schedule.Steps (Justified I) ms.length r u}
  | r, [] => some ⟨r,.nil⟩
  | r, (p,n)::ms => do
    let ⟨u, first⟩ ← one I r p n
    let ⟨v, rest⟩ ← walk I u ms
    return ⟨v, .cons first rest⟩

def replay (I : Input) (ms : List (Nat × Nat)) : Option State :=
  (walk I ⟨I.net, []⟩ ms).map fun u => ⟨u.val⟩

theorem replay_justified (h : replay I ms = some s) :
    Schedule.Steps (Justified I) ms.length ⟨I.net, []⟩ s.ref := by
  obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact u.property

private theorem forget (steps : Schedule.Steps (Justified I) k r u) :
    Schedule.Steps (RefStep (oracle I)) k r u := by
  induction steps with
  | nil => exact .nil
  | cons edge _ ih => exact .cons edge.1 ih

theorem replay_sound (h : replay I ms = some s) :
    Schedule.Steps (RefStep (oracle I)) ms.length ⟨I.net, []⟩ s.ref :=
  forget (replay_justified h)

end S8S10.PortOrigin.Lineage
