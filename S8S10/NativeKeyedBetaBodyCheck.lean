import S8S10.NativeKeyedBetaBody

/-! Finite decision procedures for the old-cursor support interface.
These do not execute or inspect the post-beta reader. -/
namespace S8S10.PortOrigin.NativeKeyedBetaBody
open NativeBalancedFanRead (rawMove positions)
open NativeKeyedBetaLeaf (ReadSafe RenameSafe)

deriving instance DecidableEq for Endpoint
deriving instance DecidableEq for Readback.View

private instance awayDecidable (i j : Nat) (e : Endpoint) : Decidable (e.away i j) := by
  cases e <;> unfold Endpoint.away <;> infer_instance

private def singletonDecision (xs : List Nat) (p : Nat → Prop) [∀ n, Decidable (p n)] :
    Decidable (∀ n, xs = [n] → p n) := by
  cases xs with
  | nil => exact .isTrue (by intro n no; cases no)
  | cons x xs => cases xs with
    | nil => exact decidable_of_iff (p x) (by simp)
    | cons y ys => exact .isTrue (by intro n no; cases no)

instance compatibleDecidable (m : NativeReadCorridorTransfer.Move K) (fuel : Nat) (left right) (e) :
    Decidable (Compatible m fuel left right e) := by
  induction fuel generalizing left right e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ c d e, Decidable (Compatible m k c d e) := ih
    dsimp only [Compatible]
    cases (m e left).1 <;> dsimp only <;> infer_instance

instance renameSafeDecidable (m : NativeReadCorridorTransfer.Move K) (fuel : Nat) (ρ) (Γ Δ) (ctx) (e) :
    Decidable (RenameSafe m fuel ρ Γ Δ ctx e) := by
  induction fuel generalizing ρ Γ Δ ctx e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ ρ Γ Δ c e, Decidable (RenameSafe m k ρ Γ Δ c e) := ih
    dsimp only [RenameSafe]
    cases (m e ctx).1 <;> dsimp only
    case binder n => exact singletonDecision (positions Γ n) (fun idx => positions Δ n = [ρ idx])
    all_goals infer_instance

instance readSafeDecidable [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j fuel : Nat) (ctx) (e) :
    Decidable (ReadSafe g key i j fuel ctx e) := by
  induction fuel generalizing ctx e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ c e, Decidable (ReadSafe g key i j k c e) := ih
    letI : Decidable (∀ n s, Readback.mate g e = some (.port n s) → n ≠ i ∧ n ≠ j) := by
      cases mate : Readback.mate g e with
      | none => exact .isTrue (by simp)
      | some ep => cases ep with
        | pin => exact .isTrue (by simp)
        | port n s => exact decidable_of_iff (n ≠ i ∧ n ≠ j) (by simp)
    dsimp only [ReadSafe]
    cases (rawMove g key e ctx).1 <;> dsimp only <;> infer_instance

instance supportedDecidable [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (argFuel : Nat) (argCtx) (fuel : Nat) (locals) (ctx) (e) :
    Decidable (Supported g key i j Γ argFuel argCtx fuel locals ctx e) := by
  induction fuel generalizing locals ctx e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ ls c e, Decidable (Supported g key i j Γ argFuel argCtx k ls c e) := ih
    dsimp only [Supported]
    split
    · infer_instance
    · cases (rawMove g key e ctx).1 <;> dsimp only <;> infer_instance

/-- Executable, old-only checker for the complete finite body support. -/
def check [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (argFuel : Nat) (argCtx : FanContext.Context K) (fuel : Nat) (locals : List Nat) (ctx : FanContext.Context K) (e : Endpoint) : Bool :=
  decide (Supported g key i j Γ argFuel argCtx fuel locals ctx e)

theorem check_iff [DecidableEq K] {key : Nat → Tag → K} :
    check g key i j Γ argFuel argCtx fuel locals ctx e = true ↔
      Supported g key i j Γ argFuel argCtx fuel locals ctx e := by simp [check]

end S8S10.PortOrigin.NativeKeyedBetaBody
