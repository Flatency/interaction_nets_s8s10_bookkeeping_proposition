import S8S10.Native
import S8S10.Readback

namespace S8S10.PortOrigin.Patch

/-- A route between the two auxiliary interfaces of a native fan/fan RHS.
In a grid the first branch is on the residual DUP− copy, the second on the DUP+ front.
False denotes the first auxiliary (physical slot 1), true the second (slot 2). -/
inductive Route where
  | direct
  | grid (copyBranch frontBranch : Bool)
  deriving Repr, DecidableEq

private def gridRoutes (rhs : Net Tag) (copy front : Nat) : List Route :=
  [false, true].filterMap fun branch =>
    match Readback.mate rhs (.port copy (1 + branch.toNat)) with
    | some (.port n 1) => if n == front then some (.grid branch false) else none
    | some (.port n 2) => if n == front then some (.grid branch true) else none
    | _ => none

/-- Inspect the wire at the positive fan's old auxiliary `i` and the one at the
negative fan's old auxiliary `j`. If both reach residual principals, read the
middle wires between those two nodes in physical auxiliary order. -/
def routes (decision i j : Bool) : List Route := Id.run do
  let some rhs := nativeRhs decision .dupPos .dupNeg | return []
  let row := Endpoint.pin i.toNat
  let col := Endpoint.pin (2 + j.toNat)
  match Readback.mate rhs row, Readback.mate rhs col with
  | some (.port copy 0), some (.port front 0) =>
    if rhs.nodes.lookup copy == some .dupNeg && rhs.nodes.lookup front == some .dupPos then
      return gridRoutes rhs copy front
  | some other, _ => if other == col then return [.direct]
  | _, _ => pure ()
  return []

def supports (decision i j : Bool) : Bool :=
  !(routes decision i j).isEmpty

theorem routes_ann (i j : Bool) :
    routes true i j = (if i == j then [.direct] else []) := by
  cases i <;> cases j <;> rfl

/-- Row i's residual uses auxiliary j, and column j's residual uses auxiliary i. -/
theorem routes_comm (i j : Bool) : routes false i j = [.grid j i] := by
  cases i <;> cases j <;> rfl

theorem supports_ann (i j : Bool) : supports true i j = (i == j) := by
  cases i <;> cases j <;> rfl

theorem supports_comm (i j : Bool) : supports false i j = true := by
  simp [supports, routes_comm]

end S8S10.PortOrigin.Patch
