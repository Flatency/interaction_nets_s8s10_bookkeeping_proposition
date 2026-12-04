import S8S10.NativeKeyedReadCore

/-! Stack algebra for a selected lambda-copy branch marker. The executable
    positive fan may consume the marker once no newer same-key bits remain. -/
namespace S8S10.PortOrigin.NativeLamFanStack

open FanContext (Context push)
open NativeBalancedFanRead (setStack action)

variable {K : Type u} [DecidableEq K]

/-- The selected branch marker is below exactly `pref` on its actual key's
    stack, with the specified older tail. Other keys are unrestricted. -/
def Protected (req : K) (b : Bool) (pref tail : List Bool) (ctx : Context K) : Prop :=
  ctx req = pref ++ b :: tail

variable {req key : K} {b c : Bool} {pref tail : List Bool} {ctx : Context K}

/-- Entering a negative fan installs the selected marker above the old
    request stack. -/
theorem start (req : K) (b : Bool) (ctx : Context K) :
    Protected req b [] (ctx req) (push req b ctx) := by
  simp [Protected,push]

/-- Pushing an unrelated key does not touch the protected marker. -/
theorem push_other (h : Protected req b pref tail ctx) (away : key ≠ req) (c : Bool) :
    Protected req b pref tail (push key c ctx) := by
  simpa [Protected,push,Ne.symm away] using h

/-- Any update at an unrelated key, including an actual pop, preserves the
    selected request stack. -/
theorem set_other (h : Protected req b pref tail ctx) (away : key ≠ req) (stack : List Bool) :
    Protected req b pref tail (setStack ctx key stack) := by
  simpa [Protected,setStack,Ne.symm away] using h

/-- A same-key push records one newer bit above the selected marker. -/
theorem push_same (h : Protected req b pref tail ctx) (c : Bool) :
    Protected req b (c :: pref) tail (push req c ctx) := by
  simpa [Protected,push] using congrArg (List.cons c) h

/-- A same-key pop is safe while a newer prefix bit remains. The update
    takes the actual stack tail, not an independently assigned test stack. -/
theorem pop_same (h : Protected req b (c :: pref) tail ctx) :
    Protected req b pref tail (setStack ctx req (ctx req).tail) := by
  simp only [Protected] at h ⊢
  simp [setStack,h]

/-- The real positive-fan action consumes the top prefix bit and keeps the
    selected marker and older tail. -/
theorem positive_above (h : Protected req b (c :: pref) tail ctx) (n : Nat) :
    action (some (.dupPos,req)) n 0 ctx =
      (.follow (.port n (if c then 2 else 1)),setStack ctx req (pref ++ b :: tail)) ∧
    Protected req b pref tail (action (some (.dupPos,req)) n 0 ctx).2 := by
  have top : ctx req = c :: (pref ++ b :: tail) := h
  simp only [action,top]
  constructor
  · trivial
  · simp [Protected,setStack]

/-- At an exposed marker, the real positive fan chooses its branch and
    removes that marker, leaving exactly the specified older tail. -/
theorem positive_marker (h : Protected req b [] tail ctx) (n : Nat) :
    action (some (.dupPos,req)) n 0 ctx =
      (.follow (.port n (if b then 2 else 1)),setStack ctx req tail) := by
  have top : ctx req = b :: tail := h
  simp [action,top]

/-- Consuming the exposed marker cannot preserve that same marker above
    the same older tail; this is the boundary of the protection invariant. -/
theorem marker_consumed (h : Protected req b [] tail ctx) (n : Nat) :
    ¬ Protected req b [] tail (action (some (.dupPos,req)) n 0 ctx).2 := by
  rw [positive_marker h]
  simp only [Protected,setStack,ite_true,List.nil_append]
  intro eq
  have lengths := congrArg List.length eq
  simp only [List.length_cons] at lengths
  omega

/-- A selected-key positive fan distinguishes an empty old stack from one
    with a new branch marker. Unconditional stack-extension invariance is
    therefore false even at a single executable action. -/
theorem empty_vs_marker (empty : ctx req = []) (b : Bool) (n : Nat) :
    action (some (.dupPos,req)) n 0 ctx ≠
      action (some (.dupPos,req)) n 0 (push req b ctx) := by
  intro same
  have views := congrArg Prod.fst same
  simp [action,empty,push] at views

/-- Restoring the actual popped head recovers the entire original context,
    including every unrelated key. -/
theorem push_setStack_of_cons (top : ctx key = b :: tail) :
    push key b (setStack ctx key tail) = ctx := by
  funext other
  by_cases same : other = key
  · subst other
    simp [push,setStack,top]
  · simp [push,setStack,same]

end S8S10.PortOrigin.NativeLamFanStack
