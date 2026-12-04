import S8S10.AffineAdminPatch
import S8S10.LampingFanRoutes
import S8S10.Readback

namespace S8S10.NativeSharingAccess

open Lamping AG
open AG.InitialOffsets (fanAt fanAt_get)

inductive Child where
  | fn | arg
  deriving DecidableEq

def Child.socket : Child → Nat
  | .fn => 1
  | .arg => 0

inductive Turn where
  | fan (node : Nat) (branch : Bool)
  | app (child : Child)
  | body

/-- Check the incoming wire and its unique node label before taking a turn.
    Native LAPP exposes result, argument and function at slots 0, 1 and 2. -/
def advance (g : Net Tag) (child : Child) (fromPort : Endpoint) : Option (Turn × Endpoint) := do
  let .port n slot ← Readback.mate g fromPort | none
  let t ← Readback.label g n
  match t, slot with
  | .dupNeg, 1 => return (.fan n false, .port n 0)
  | .dupNeg, 2 => return (.fan n true, .port n 0)
  | .lapp, 0 => return (.app child, .port n (child.socket + 1))
  | .app, 2 => return (.app child, .port n (if child = .fn then 0 else 1))
  | .lam, 0 => return (.body, .port n 2)
  | _, _ => none

def throughTwo (g : Net Tag) (branch : Bool) (child : Child) :
    Option (Turn × Turn × Endpoint) := do
  let (first, middle) ← advance g child (.pin (2 + branch.toNat))
  let (second, out) ← advance g child middle
  return (first, second, ← Readback.mate g out)

def Turn.word : Turn → Lambda.Path
  | .app .fn => [.fn]
  | .app .arg => [.arg]
  | .body => [.body]
  | .fan .. => []

def Turn.act (level : Nat → Nat) (a : Context) : Turn → Context
  | .fan n b => fanAt (level n) b a
  | _ => a

/-- The effects used below are the passages of the indexed sharing calculus. -/
theorem passage (level : Nat → Nat) (a : Context) (turn : Turn) :
    match turn with
    | .fan n b => Traversal (level n) (.op .fan) (.inr b) (.inl ()) a (turn.act level a)
    | .app .fn => ∀ i, Traversal i (.op .app) appCtx (.inl ()) a (turn.act level a)
    | .app .arg => ∀ i, Traversal i (.op .app) appCtx appArg a (turn.act level a)
    | .body => ∀ i, Traversal i (.op .lam) (.inl ()) lamBody a (turn.act level a) := by
  cases turn with
  | fan n b => exact .direct (InitialOffsets.Event.apply_rel (.fan (level n) b) a)
  | app c => cases c with
    | fn => exact fun _ => .direct (.appFun a)
    | arg => exact fun _ => .direct (.appArg a)
  | body => exact fun _ => .direct (.lamBody a)

def observe (level : Nat → Nat) (a : Context) (r : Option (Turn × Turn × Endpoint)) :
    Option (Endpoint × Lambda.Path × Context) :=
  r.map fun (first, second, out) =>
    (out, first.word ++ second.word, second.act level (first.act level a))

theorem frozen_before (b : Bool) (c : Child) :
    throughTwo (AffineAdminPatch.redex .lapp .dupNeg) b c =
      some (.fan 1 b, .app c, .pin c.socket) := by
  cases b <;> cases c <;> rfl

theorem frozen_after (choice b : Bool) (c : Child) :
    (nativeRhs choice .lapp .dupNeg).bind (fun g => throughTwo g b c) =
      some (.app c, .fan (2 + c.socket) b, .pin c.socket) := by
  cases choice <;> cases b <;> cases c <;> rfl

private theorem fan_level_iff (i j : Nat) (b : Bool) :
    (∀ a, fanAt i b a = fanAt j b a) ↔ i = j := by
  refine ⟨fun h => ?_, fun eq _ => eq ▸ rfl⟩
  apply Classical.byContradiction
  intro ne
  have atIndex := congrArg (fun a : Context => a.get i) (h Context.empty)
  cases b <;> simp [fanAt_get, ne, InitialOffsets.mark] at atIndex

/-- Copying at a frozen result is a path commutation even though the
    classical application's result is an auxiliary port. The required
    correspondence of levels is recovered from the observations. -/
theorem frozen_access_iff (old fresh : Nat → Nat) (choice b : Bool) (c : Child) :
    (∀ a, observe old a (throughTwo (AffineAdminPatch.redex .lapp .dupNeg) b c) =
      observe fresh a ((nativeRhs choice .lapp .dupNeg).bind (fun g => throughTwo g b c))) ↔
      old 1 = fresh (2 + c.socket) := by
  rw [frozen_before, frozen_after]
  simpa [observe, Turn.act, Turn.word] using (fan_level_iff (old 1) (fresh (2 + c.socket)) b)

theorem lam_before (b : Bool) :
    throughTwo (AffineAdminPatch.redex .lam .dupNeg) b .fn =
      some (.fan 1 b, .body, .pin 1) := by cases b <;> rfl

theorem lam_after (choice b : Bool) :
    (nativeRhs choice .lam .dupNeg).bind (fun g => throughTwo g b .fn) =
      some (.body, .fan 3 b, .pin 1) := by cases choice <;> cases b <;> rfl

theorem lam_body_access_iff (old fresh : Nat → Nat) (choice b : Bool) :
    (∀ a, observe old a (throughTwo (AffineAdminPatch.redex .lam .dupNeg) b .fn) =
      observe fresh a ((nativeRhs choice .lam .dupNeg).bind (fun g => throughTwo g b .fn))) ↔
      old 1 = fresh 3 := by
  rw [lam_before, lam_after]
  simpa [observe, Turn.act, Turn.word] using (fan_level_iff (old 1) (fresh 3) b)

/-- Starting at the old binder socket, locate the copied lambda by following
    actual wires through the positive fan, including its output slot. -/
def binderCopy (g : Net Tag) (b : Bool) : Option Nat := do
  let .port front 0 ← Readback.mate g (.pin 0) | none
  guard ((← Readback.label g front) == .dupPos)
  let .port binder 1 ← Readback.mate g (.port front (b.toNat + 1)) | none
  guard ((← Readback.label g binder) == .lam)
  return binder

def bodyCopy (g : Net Tag) (b : Bool) : Option Nat := do
  let .port binder 0 ← Readback.mate g (.pin (2 + b.toNat)) | none
  guard ((← Readback.label g binder) == .lam)
  return binder

theorem copied_lambda (choice b : Bool) :
    (nativeRhs choice .lam .dupNeg).bind (binderCopy · b) = some b.toNat ∧
    (nativeRhs choice .lam .dupNeg).bind (bodyCopy · b) = some b.toNat := by
  cases choice <;> cases b <;> exact ⟨rfl,rfl⟩

/-- Comparing contexts across the copied body and variable selects exactly
    the physical binder reached on that branch and preserves outer scope. -/
theorem copied_binding (choice x y : Bool) (i width : Nat) (visible : i < width)
    (a b : Context) :
    Context.SameShell width (fanAt i x a) (fanAt i y b) ↔
      (nativeRhs choice .lam .dupNeg).bind (bodyCopy · x) =
        (nativeRhs choice .lam .dupNeg).bind (binderCopy · y) ∧
      Context.SameShell width a b := by
  rw [InitialOffsets.fanAt_same_shell_iff a b i width visible,
    (copied_lambda choice x).2, (copied_lambda choice y).1]
  cases x <;> cases y <;> simp

/-- The two output fans inherit the consumed request. Outside those births
    this update leaves the ambient assignment available for later visits. -/
def inheritRequest (level : Nat → Nat) (fan base n : Nat) : Nat :=
  if n = base + 2 ∨ n = base + 3 then level fan else level n

/-- A real contraction allocates into an arbitrary host graph. The pointer
    to the request is the negative parent. No label comparison is supplied
    between the old graph and the two freshly allocated fans. -/
theorem frozen_in_context (g : Net Tag) (pos neg : Nat) (level : Nat → Nat)
    (choice b : Bool) (c : Child) {rhs : Net Tag} (patch : nativeRhs choice .lapp .dupNeg = some rhs) :
    (contract nativeSignature g pos neg .lapp .dupNeg rhs).HasWire
      (.port (g.nextId + b.toNat) (c.socket + 1))
      (.port (g.nextId + (2 + c.socket)) (b.toNat + 1)) ∧
    ∀ a, observe (fun _ => level neg) a (throughTwo (AffineAdminPatch.redex .lapp .dupNeg) b c) =
      observe (fun n => inheritRequest level neg g.nextId (g.nextId + n)) a (throughTwo rhs b c) := by
  constructor
  · apply contract_internal_wire
    cases choice <;> cases patch <;> cases b <;> cases c <;> decide
  · have h := (frozen_access_iff (fun _ => level neg)
        (fun n => inheritRequest level neg g.nextId (g.nextId + n)) choice b c).mpr
        (by cases c <;> simp [inheritRequest, Child.socket])
    simpa [patch] using h

theorem lam_in_context (g : Net Tag) (pos neg : Nat) (level : Nat → Nat)
    (choice b : Bool) {rhs : Net Tag} (patch : nativeRhs choice .lam .dupNeg = some rhs) :
    (contract nativeSignature g pos neg .lam .dupNeg rhs).HasWire
      (.port (g.nextId + b.toNat) 1) (.port (g.nextId + 2) (b.toNat + 1)) ∧
    (contract nativeSignature g pos neg .lam .dupNeg rhs).HasWire
      (.port (g.nextId + b.toNat) 2) (.port (g.nextId + 3) (b.toNat + 1)) ∧
    ∀ a, observe (fun _ => level neg) a (throughTwo (AffineAdminPatch.redex .lam .dupNeg) b .fn) =
      observe (fun n => inheritRequest level neg g.nextId (g.nextId + n)) a (throughTwo rhs b .fn) := by
  refine ⟨contract_internal_wire _ _ _ _ _ _ ?_, contract_internal_wire _ _ _ _ _ _ ?_, ?_⟩
  · cases choice <;> cases patch <;> cases b <;> decide
  · cases choice <;> cases patch <;> cases b <;> decide
  · have h := (lam_body_access_iff (fun _ => level neg)
        (fun n => inheritRequest level neg g.nextId (g.nextId + n)) choice b).mpr
        (by simp [inheritRequest])
    simpa [patch] using h

end S8S10.NativeSharingAccess
