import S8S10.NativeKeyedReadCore
import S8S10.PassiveReadNormal
import S8S10.ReadbackSockets

/-! A child of the raw keyed reader has a unique predecessor on the
same regular graph. This is a proof-side inverse, not a native rule. -/
namespace S8S10.PortOrigin.NativeKeyedCursorInverse
open NativeBalancedFanRead (action rawMove setStack)
open NativeOrdinaryComponentRead (classify)
open FanContext (Context push)

abbrev Cursor (K : Type u) := Endpoint × Context K

/-- Syntax branch and opened lambda frame carried by one child move.
Transparent hops carry neither. -/
inductive Child : Readback.View → Endpoint → List Branch → List Nat → Prop
  | body : Child (.abstraction n) (.port n 2) [.body] [n]
  | fn : Child (.application f a) f [.fn] []
  | arg : Child (.application f a) a [.arg] []
  | follow : Child (.follow e) e [] []

variable {K : Type u} [DecidableEq K] {key : Nat → Tag → K}

def Layer (g : Net Tag) (key : Nat → Tag → K) (src dst : Cursor K)
    (path : List Branch) (frames : List Nat) : Prop :=
  let (v,next) := rawMove g key src.1 src.2
  dst.2 = next ∧ Child v dst.1 path frames

theorem Layer.of_move (mv : rawMove g key e st = (v,next)) (child : Child v q p frames) :
    Layer g key (e,st) (q,next) p frames := by
  simp only [Layer,mv]
  exact ⟨trivial,child⟩

private def inverseAction (tag : Option Tag) (key : Tag → K) (slot : Nat) (st : Context K) :
    Option (Nat × Context K) :=
  match tag,slot with
  | some .lam,2 => some (0,st)
  | some .app,0 | some .app,1 => some (2,st)
  | some .lapp,1 | some .lapp,2 => some (0,st)
  | some .frc,0 | some .nfrcNeg,0 | some .nfrcPos,0 => some (1,st)
  | some .frc,1 | some .nfrcNeg,1 | some .nfrcPos,1 => some (0,st)
  | some .dupNeg,0 =>
    match st (key .dupNeg) with
    | [] => none
    | b::tail => some (if b then 2 else 1,setStack st (key .dupNeg) tail)
  | some .dupPos,1 => some (0,push (key .dupPos) false st)
  | some .dupPos,2 => some (0,push (key .dupPos) true st)
  | _,_ => none

private theorem unpush (st : Context K) (name : K) (b : Bool) :
    setStack (push name b st) name (st name) = st := by
  funext k
  by_cases h : k = name <;> simp [setStack,push,h]

private theorem repush {st : Context K} (h : st name = b :: tail) : push name b (setStack st name tail) = st := by
  funext k
  by_cases eq : k = name
  · subst k
    simp [push,setStack,h]
  · simp [push,setStack,eq]

private theorem no_stuck (h : Child .stuck e path frames) : False := by cases h
private theorem no_binder (h : Child (.binder n) e path frames) : False := by cases h

set_option maxHeartbeats 1800000 in
private theorem inverse_action (tag : Option Tag) (key : Tag → K) (n slot : Nat)
    (old : Context K) {v out} (mv : action (tag.map fun a => (a,key a)) n slot old = (v,out))
    (child : Child v e path frames) :
    ∃ outSlot, e = .port n outSlot ∧ inverseAction tag key outSlot out = some (slot,old) := by
  cases tag with
  | none =>
    simp [action,classify] at mv
    cases mv.1
    exact (no_stuck child).elim
  | some a =>
    cases a <;> rcases slot with _|_|_|k <;>
      simp [action,classify] at mv
    all_goals try
      obtain ⟨rfl,rfl⟩ := mv
      first
      | exact (no_stuck child).elim
      | exact (no_binder child).elim
      | cases child <;> exact ⟨_,rfl,rfl⟩
    case some.dupNeg.succ.zero =>
      obtain ⟨rfl,rfl⟩ := mv
      cases child
      have top : push (key .dupNeg) false old (key .dupNeg) = false :: old (key .dupNeg) := by simp [push]
      exact ⟨0,rfl,by simp only [inverseAction,top]; rw [unpush]; rfl⟩
    case some.dupNeg.succ.succ.zero =>
      obtain ⟨rfl,rfl⟩ := mv
      cases child
      have top : push (key .dupNeg) true old (key .dupNeg) = true :: old (key .dupNeg) := by simp [push]
      exact ⟨0,rfl,by simp only [inverseAction,top]; rw [unpush]; rfl⟩
    case some.dupPos.zero =>
      cases h : old (key .dupPos) with
      | nil =>
        rw [h] at mv
        cases mv
        cases child
      | cons b tail =>
        rw [h] at mv
        cases mv
        cases child
        cases b
        · exact ⟨1,rfl,by rw [inverseAction,repush h]⟩
        · exact ⟨2,rfl,by rw [inverseAction,repush h]⟩


/-- Given the child socket, recover the old inspection slot and stack
locally, then reverse the one wire the old cursor inspected. -/
def predecessor (g : Net Tag) (key : Nat → Tag → K) : Cursor K → Option (Cursor K)
  | (.pin _,_) => none
  | (.port n slot,st) => (inverseAction (Readback.label g n) (key n) slot st).bind
    fun old => (Readback.mate g (.port n old.1)).map fun older => (older,old.2)

theorem predecessor_of_layer (reg : FanNativeWires.Regular g)
    (h : Layer g key src dst path frames) : predecessor g key dst = some src := by
  obtain ⟨e,old⟩ := src
  obtain ⟨q,out⟩ := dst
  unfold Layer at h
  cases wire : Readback.mate g e with
  | none => exact (no_stuck (by simpa [rawMove,wire] using h.2)).elim
  | some other =>
    cases other with
    | pin p => exact (no_stuck (by simpa [rawMove,wire] using h.2)).elim
    | port n slot =>
      obtain ⟨v,next,mv⟩ : ∃ v next,
          action ((Readback.label g n).map fun t => (t,key n t)) n slot old = (v,next) :=
        ⟨_,_,rfl⟩
      simp only [rawMove,wire,mv] at h
      obtain ⟨rfl,child⟩ := h
      obtain ⟨j,rfl,undo⟩ := inverse_action _ _ _ _ _ mv child
      have back := ReadbackSockets.mate_of_wire reg (PassiveReadNormal.mate_wire wire).symm
      simp [predecessor,undo,back]

theorem unique_parent (reg : FanNativeWires.Regular g)
    (left : Layer g key a c p f) (right : Layer g key b c q h) : a = b :=
  Option.some.inj ((predecessor_of_layer reg left).symm.trans (predecessor_of_layer reg right))

private theorem app_distinct
    (h : (rawMove g key e st).1 = .application f a) : f ≠ a := by
  unfold rawMove at h
  cases wire : Readback.mate g e <;> simp only [wire] at h
  · cases h
  · rename_i other
    cases other with
    | pin n => cases h
    | port n slot =>
      cases tag : Readback.label g n with
      | none => simp [action,classify,tag] at h
      | some t =>
        cases t <;> rcases slot with _|_|_|k <;>
          simp [action,classify,tag] at h
        all_goals
          first
          | obtain ⟨rfl,rfl⟩ := h
            simp
          | split at h <;> cases h

private theorem layer_same_labels (h : Layer g key a b p f) (j : Layer g key a b q r) :
    p = q ∧ f = r := by
  obtain ⟨dest,out⟩ := b
  obtain ⟨v,next,mv⟩ : ∃ v next, rawMove g key a.1 a.2 = (v,next) := ⟨_,_,rfl⟩
  simp only [Layer,mv] at h j
  have parents := h.2
  have other := j.2
  cases parents <;> cases other <;>
    first | exact ⟨rfl,rfl⟩ | exact (app_distinct (congrArg Prod.fst mv) rfl).elim

/-- A rooted route records actual child moves, including transparent
ones, in physical order. Frames here are ordered outermost first. -/
inductive Route (g : Net Tag) (key : Nat → Tag → K) (root : Cursor K) :
    Cursor K → Nat → List Branch → List Nat → Prop
  | start : Route g key root root 0 [] []
  | extend (pre : Route g key root prev n p fs) (edge : Layer g key prev dst q gs) :
      Route g key root dst (n+1) (p ++ q) (fs ++ gs)

/-- At a boundary pin the predecessor is absent. Backwards induction
therefore fixes the depth, source address and lambda visits of a cursor. -/
theorem Route.unique (reg : FanNativeWires.Regular g)
    (left : Route g key (.pin pin,st) end_ n p f)
    (right : Route g key (.pin pin,st) end_ m q h) :
    n = m ∧ p = q ∧ f = h := by
  induction left generalizing m q h with
  | start =>
    cases right with
    | start => exact ⟨rfl,rfl,rfl⟩
    | extend pre edge => have impossible := predecessor_of_layer reg edge; cases impossible
  | extend pre edge ih =>
    cases right with
    | start => have impossible := predecessor_of_layer reg edge; cases impossible
    | extend other move =>
      have eq := unique_parent reg edge move
      cases eq
      obtain ⟨rfl,rfl,rfl⟩ := ih other
      obtain ⟨rfl,rfl⟩ := layer_same_labels edge move
      exact ⟨rfl,rfl,rfl⟩

theorem Route.append (first : Route g key start_ mid n p f)
    (last : Route g key mid end_ m q h) :
    Route g key start_ end_ (n+m) (p ++ q) (f ++ h) := by
  induction last with
  | start => simpa using first
  | extend pre edge ih =>
    simp only [Nat.add_succ,← List.append_assoc]; exact Route.extend ih edge

/-- A reachable cursor cannot recur after a nonempty sequence of raw
reader children. The claim does not imply termination: the full keyed
context can change unboundedly. -/
theorem Route.no_return (reg : FanNativeWires.Regular g)
    (rooted : Route g key (.pin pin,st) end_ n p f)
    (loop : Route g key end_ end_ m q h) (nonempty : 0 < m) : False := by
  have depth := ((rooted.append loop).unique reg rooted).1
  omega

end S8S10.PortOrigin.NativeKeyedCursorInverse
