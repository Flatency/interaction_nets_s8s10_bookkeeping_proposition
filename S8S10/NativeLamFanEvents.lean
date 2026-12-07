import S8S10.NativeLamObservedGeometry

/-! Events of one chosen fan key are extracted from actual physical reader
inspection, independently of the current stack. A recursive child step
then certifies the exact effect of that event on the selected stack. -/
namespace S8S10.PortOrigin.NativeLamFanEvents

open NativeBalancedFanRead (rawMove action setStack)
open NativeLamNonfrontPath (Child)
open FanContext (Context push)

inductive Event where
  | idle
  | push (bit : Bool)
  | pop
  deriving DecidableEq, Repr

/-- Partial stack execution records underflow explicitly. -/
def applyEvent : Event → List Bool → Option (List Bool)
  | .idle, stack => some stack
  | .push bit, stack => some (bit :: stack)
  | .pop, [] => none
  | .pop, _ :: tail => some tail

/-- The only physical slots which change a fan stack. -/
def slotEvent : Tag → Nat → Event
  | .dupNeg, 1 => .push false
  | .dupNeg, 2 => .push true
  | .dupPos, 0 => .pop
  | _, _ => .idle

variable [DecidableEq K]

/-- Decode from the actual mate, unambiguous label, slot and key equality.
No current context, read result, or assumed stack effect is consulted. -/
def eventAt (g : Net Tag) (key : Nat → Tag → K) (target : K) (e : Endpoint) : Event :=
  match Readback.mate g e with
  | some (.port n slot) =>
    match Readback.label g n with
    | some tag => if key n tag = target then slotEvent tag slot else .idle
    | none => .idle
  | _ => .idle

private theorem action_other (away : nodeKey ≠ target)
    (tag : Tag) (n slot : Nat) (ctx : Context K) :
    (action (some (tag,nodeKey)) n slot ctx).2 target = ctx target := by
  cases tag <;> rcases slot with _ | _ | _ | slot <;> try rfl
  all_goals try simp [action,push,Ne.symm away]
  cases hit : ctx nodeKey with
  | nil => rfl
  | cons b tail => simp [setStack,Ne.symm away]

private theorem action_effect (tag : Tag) (n slot : Nat) (nodeKey target : K)
    (ctx : Context K) (child : Child (action (some (tag,nodeKey)) n slot ctx).1 out) :
    applyEvent (if nodeKey = target then slotEvent tag slot else .idle) (ctx target) =
      some ((action (some (tag,nodeKey)) n slot ctx).2 target) := by
  by_cases same : nodeKey = target
  · subst nodeKey
    rw [if_pos rfl]
    cases tag <;> rcases slot with _ | _ | _ | slot <;> try rfl
    · simp [slotEvent,applyEvent,action,push]
    · simp [slotEvent,applyEvent,action,push]
    · cases hit : ctx target with
      | nil =>
        have stuck : Child .stuck out := by simpa only [action,hit] using child
        cases stuck
      | cons b tail => simp [slotEvent,applyEvent,action,hit,setStack]
  · rw [if_neg same]
    simp only [applyEvent,action_other same tag n slot ctx]

/-- Every actual recursive reader step executes exactly its physically
extracted event on the target stack. Child rules out a positive-fan
underflow, whose actual reader view would be stuck. -/
theorem step_effect {key : Nat → Tag → K} (target : K)
    (move : rawMove g key e ctx = (view,next)) (child : Child view out) :
    applyEvent (eventAt g key target e) (ctx target) = some (next target) := by
  have good : view ≠ .stuck := by cases child <;> intro bad <;> cases bad
  obtain ⟨n,slot,tag,mate,label⟩ := NativeLamObservedGeometry.raw_nonstuck move good
  have actual : action (some (tag,key n tag)) n slot ctx = (view,next) := by
    simpa only [rawMove,mate,label,Option.map_some] using move
  have physicalChild : Child (action (some (tag,key n tag)) n slot ctx).1 out := by
    rw [actual]
    exact child
  have effect := action_effect tag n slot (key n tag) target ctx physicalChild
  simpa only [eventAt,mate,label,actual] using effect

/-- A negative-fan auxiliary on the target key pushes its physical branch bit. -/
theorem push_effect {key : Nat → Tag → K}
    (move : rawMove g key e ctx = (view,next)) (child : Child view out)
    (event : eventAt g key target e = .push bit) :
    next target = bit :: ctx target := by
  have effect := step_effect target move child
  rw [event] at effect
  exact (Option.some.inj effect).symm

/-- A positive principal on the target key really has a head and removes
exactly that head. Existence is derived from its actual recursive child. -/
theorem pop_effect {key : Nat → Tag → K}
    (move : rawMove g key e ctx = (view,next)) (child : Child view out)
    (event : eventAt g key target e = .pop) :
    ∃ bit tail, ctx target = bit :: tail ∧ next target = tail := by
  have effect := step_effect target move child
  rw [event] at effect
  cases stack : ctx target with
  | nil =>
    simp only [stack,applyEvent] at effect
    cases effect
  | cons bit tail =>
    exact ⟨bit,tail,rfl,(Option.some.inj (by simpa only [stack,applyEvent] using effect)).symm⟩

/-- Every other physical inspection leaves this target stack unchanged. -/
theorem idle_effect {key : Nat → Tag → K}
    (move : rawMove g key e ctx = (view,next)) (child : Child view out)
    (event : eventAt g key target e = .idle) : next target = ctx target := by
  have effect := step_effect target move child
  rw [event] at effect
  exact (Option.some.inj effect).symm

end S8S10.PortOrigin.NativeLamFanEvents
