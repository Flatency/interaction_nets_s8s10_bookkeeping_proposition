import S8S10.NativeLamFanTrace

/-! Observer-local supply for an actual fan pop. All counts refer to one
actual recursive root descent, never the union of both APP children or a
rewrite history. No complete read or destination-read hypothesis is used. -/
namespace S8S10.PortOrigin.NativeLamRootSupply

open NativeLamFanEvents (Event applyEvent eventAt)
open NativeLamFanWord (run)
open NativeLamFanTrace (Events)
open NativeBalancedFanRead (rawMove action)

/-- Count only physically observed pushes of the chosen key. -/
def pushes : List Event → Nat
  | [] => 0
  | .push _ :: rest => pushes rest + 1
  | _ :: rest => pushes rest

/-- Count only physically observed pops of the chosen key. -/
def pops : List Event → Nat
  | [] => 0
  | .pop :: rest => pops rest + 1
  | _ :: rest => pops rest

/-- Stack-length conservation includes the observer's initial stack. -/
theorem run_conservation (hit : run word initial = some final) :
    final.length + pops word = initial.length + pushes word := by
  induction word generalizing initial final with
  | nil => cases hit; simp [pops,pushes]
  | cons event rest ih =>
    cases event with
    | idle =>
      simp only [run,applyEvent,Option.bind_some] at hit
      simpa only [pops,pushes] using ih hit
    | push bit =>
      simp only [run,applyEvent,Option.bind_some] at hit
      have h := ih hit
      simp only [List.length_cons] at h
      simp only [pops,pushes]
      omega
    | pop =>
      cases initial with
      | nil => simp [run,applyEvent] at hit
      | cons bit tail =>
        simp only [run,applyEvent,Option.bind_some] at hit
        have h := ih hit
        simp only [pops,pushes,List.length_cons]
        omega

variable [DecidableEq K]

/-- Conservation is a conclusion of the actual reader path. In particular
there is no stack-effect equation stored as an additional path premise. -/
theorem conservation {key : Nat → Tag → K}
    (path : Events g key q p owners word z) :
    (z.cursor.2 q).length + pops word = (p.cursor.2 q).length + pushes word :=
  run_conservation path.effect

/-- Empty-root supply is exactly the excess of observed pushes over pops.
Other keys may have arbitrary initial stacks. -/
theorem empty_conservation {key : Nat → Tag → K}
    (path : Events g key q p owners word z) (empty : p.cursor.2 q = []) :
    (z.cursor.2 q).length + pops word = pushes word := by
  simpa only [empty,List.length_nil,Nat.zero_add] using conservation path

/-- The next actual positive principal is nonstuck exactly when its same
observer path has an unconsumed supply. This includes preloaded stacks. -/
theorem pop_available_iff {key : Nat → Tag → K}
    (path : Events g key q p owners word z)
    (mate : Readback.mate g z.cursor.1 = some (.port front 0))
    (label : Readback.label g front = some .dupPos)
    (sameKey : key front .dupPos = q) :
    (rawMove g key z.cursor.1 z.cursor.2).1 ≠ .stuck ↔
      pops word < (p.cursor.2 q).length + pushes word := by
  have balance := conservation path
  cases stack : z.cursor.2 q with
  | nil =>
    have layer : rawMove g key z.cursor.1 z.cursor.2 = (.stuck,z.cursor.2) := by
      simp only [rawMove,mate,label,Option.map_some,sameKey,action,stack]
    rw [layer]
    simp only [stack,List.length_nil,Nat.zero_add] at balance
    simp only [ne_eq,not_true_eq_false,false_iff]
    omega
  | cons bit tail =>
    have layer : (rawMove g key z.cursor.1 z.cursor.2).1 =
        .follow (.port front (bit.toNat+1)) := by
      cases bit <;> simp only [rawMove,mate,label,Option.map_some,sameKey,action,stack]
      all_goals rfl
    rw [layer]
    constructor
    · intro _
      simp only [stack,List.length_cons] at balance
      omega
    · intro _ bad
      cases bad

/-- For an empty observer input, a second pop needs at least two earlier
pushes on THIS path. They need not lie between the two pops. -/
theorem second_pop_iff {key : Nat → Tag → K}
    (path : Events g key q p owners word z) (empty : p.cursor.2 q = [])
    (onePop : pops word = 1)
    (mate : Readback.mate g z.cursor.1 = some (.port front 0))
    (label : Readback.label g front = some .dupPos)
    (sameKey : key front .dupPos = q) :
    (rawMove g key z.cursor.1 z.cursor.2).1 ≠ .stuck ↔ 2 ≤ pushes word := by
  rw [pop_available_iff path mate label sameKey,empty,List.length_nil,Nat.zero_add,onePop]
  omega

/-- Reusable single-supply class: once its one possible bit has been popped,
a second same-key principal has no recursive child, for every other-key stack. -/
theorem no_second_pop {key : Nat → Tag → K}
    (path : Events g key q p owners word z) (empty : p.cursor.2 q = [])
    (onePop : pops word = 1) (singleSupply : pushes word ≤ 1)
    (mate : Readback.mate g z.cursor.1 = some (.port front 0))
    (label : Readback.label g front = some .dupPos)
    (sameKey : key front .dupPos = q) :
    rawMove g key z.cursor.1 z.cursor.2 = (.stuck,z.cursor.2) := by
  have balance := empty_conservation path empty
  have length : (z.cursor.2 q).length = 0 := by omega
  have stack := List.length_eq_zero_iff.mp length
  simp only [rawMove,mate,label,Option.map_some,sameKey,action,stack]

end S8S10.PortOrigin.NativeLamRootSupply
