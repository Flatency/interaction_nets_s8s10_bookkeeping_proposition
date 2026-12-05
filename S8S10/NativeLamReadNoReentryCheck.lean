import S8S10.NativeLamReadTrace

/-! A finite check of the actual old reader tree. Together with successful
    reading at the same fuel, the check rules out owner re-entry on every
    actual recursive descendant. No unselected fan branch is inspected. -/
namespace S8S10.PortOrigin.NativeLamReadNoReentryCheck

open NativeReadCorridorTransfer (Move)
open NativeRelationalRead (Point step read reposition under)
open NativeLamReadTrace (Trace)

variable {K : Type u} {m : Move K} {p z : Point K}

/-- Inspect only the actual reader view and returned context. Application
    visits both children; a transparent fan view has one chosen successor.
    Fuel zero is harmless only when paired with successful-read evidence. -/
def Avoid (m : Move K) (owner : Nat) : Nat → Point K → Prop
  | 0, _ => True
  | fuel+1, p =>
    match step m p with
    | (.follow e,ctx) => Avoid m owner fuel (reposition p (e,ctx))
    | (.abstraction n,ctx) => n ≠ owner ∧ Avoid m owner fuel (under p n ctx)
    | (.application fn arg,ctx) =>
        Avoid m owner fuel (reposition p (fn,ctx)) ∧
        Avoid m owner fuel (reposition p (arg,ctx))
    | _ => True

/-- Structural decidability evaluates the same actual selected tree; no
comparison of context functions or classical choice is needed. -/
instance instDecidableAvoid (m : Move K) (owner fuel : Nat) (p : Point K) :
    Decidable (Avoid m owner fuel p) := by
  induction fuel generalizing p with
  | zero => exact isTrue trivial
  | succ fuel ih =>
    letI (q : Point K) : Decidable (Avoid m owner fuel q) := ih q
    unfold Avoid
    split <;> infer_instance

/-- A follow layer checks exactly its actual selected successor and returned
    context. No alternative fan branch is an obligation of the check. -/
theorem follow_iff (layer : step m p = (.follow e,ctx)) :
    Avoid m owner (fuel+1) p ↔ Avoid m owner fuel (reposition p (e,ctx)) := by
  simp only [Avoid,layer]

/-- Success supplies positive fuel at this point; its actual abstraction
    is therefore among the layers inspected by the finite check. -/
theorem current_not_owner (hit : read m fuel p = some term)
    (checked : Avoid m owner fuel p) (next : FanContext.Context K) :
    step m p ≠ (.abstraction owner,next) := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    intro same
    simp only [Avoid,same,ne_self_iff_false,false_and] at checked

/-- Follow any actual recursive trace through a successful checked read.
    The terminal point inherits both successful reading and the check at
    its remaining fuel; every traversed layer spends one unit of fuel. -/
theorem along_trace (hit : read m fuel p = some term)
    (checked : Avoid m owner fuel p) (path : Trace m p owners z) :
    ∃ remaining body, read m remaining z = some body ∧ Avoid m owner remaining z := by
  induction path generalizing fuel term with
  | refl => exact ⟨fuel,term,hit,checked⟩
  | follow move tail ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,
        NativeBalancedFanRead.decode.eq_2,move] at hit
      simp only [Avoid,move] at checked
      exact ih hit checked
  | lam move tail ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,
        NativeBalancedFanRead.decode.eq_2,move] at hit
      simp only [Avoid,move] at checked
      obtain ⟨body,seen,_⟩ := Option.map_eq_some_iff.mp hit
      exact ih seen checked.2
  | app_fn move tail ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,
        NativeBalancedFanRead.decode.eq_2,move] at hit
      simp only [Avoid,move] at checked
      obtain ⟨fn,seen,_⟩ := Option.bind_eq_some_iff.mp hit
      exact ih seen checked.1
  | app_arg move tail ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,
        NativeBalancedFanRead.decode.eq_2,move] at hit
      simp only [Avoid,move] at checked
      obtain ⟨fn,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,seen,_⟩ := Option.map_eq_some_iff.mp rest
      exact ih seen checked.2

/-- The finite check, with success at the very same fuel, establishes the
    unbounded no-re-entry condition on all actual finite reader traces. -/
theorem no_reentry (hit : read m fuel p = some term)
    (checked : Avoid m owner fuel p) (path : Trace m p owners z)
    (next : FanContext.Context K) : step m z ≠ (.abstraction owner,next) := by
  obtain ⟨remaining,body,seen,avoided⟩ := along_trace hit checked path
  exact current_not_owner seen avoided next

end S8S10.PortOrigin.NativeLamReadNoReentryCheck
