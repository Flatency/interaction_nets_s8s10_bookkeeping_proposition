import S8S10.Native

namespace S8S10.AffineAdminPatch

open ContractWire

/-- Fan-free native steps that only move, discharge or activate demand. -/
def administrative : Tag → Tag → Bool
  | .lam, .frc | .lam, .nfrcNeg => true
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg => true
  | .nfrcPos, .app | .nfrcPos, .frc | .nfrcPos, .nfrcNeg => true
  | _, _ => false

theorem administrative_iff (a b : Tag) :
    administrative a b = true ↔ a.principal = .pos ∧ b.principal = .neg ∧
      a ≠ .dupPos ∧ b ≠ .dupNeg ∧ a ≠ .eraPos ∧ b ≠ .eraNeg ∧ ¬ (a = .lam ∧ b = .app) := by
  cases a <;> cases b <;> decide

/-- Native rules whose complete ordered syntax incidence survives unary
    suppression. This also covers a fan or eraser crossing a unary demand
    on either side of the active pair. -/
def shapePreserving : Tag → Tag → Bool
  | .nfrcPos, .dupNeg | .nfrcPos, .eraNeg => true
  | .dupPos, .frc | .dupPos, .nfrcNeg | .eraPos, .frc | .eraPos, .nfrcNeg => true
  | a,b => administrative a b

theorem shape_of_administrative (h : administrative a b = true) : shapePreserving a b = true := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Open active pair. Pins first enumerate the positive auxiliaries and then
    the negative auxiliaries, exactly as in the physical contract operation. -/
def redex (a b : Tag) : Net Tag :=
  let pins (id offset width : Nat) := (List.range width).map fun k =>
    (Endpoint.pin (offset+k),Endpoint.port id (k+1))
  ⟨[(0,a),(1,b)],[(.port 0 0,.port 1 0)] ++ pins 0 0 a.aux.length ++
    pins 1 a.aux.length b.aux.length⟩

def unary : Tag → Bool
  | .frc | .nfrcNeg | .nfrcPos => true
  | _ => false

def syntaxTag : Tag → Tag
  | .lapp => .app
  | a => a

def syntaxSlot : Tag → Nat → Nat
  | .lapp,0 => 2
  | .lapp,2 => 0
  | _,k => k

def kept (g : Net Tag) := g.nodes.filter (fun n => !unary n.2)

/-- Surviving nodes are named by their order amongst survivors. Pins retain
    their original number; the binder of a lambda always remains port 1. -/
def projectEnd (g : Net Tag) : Endpoint → Joint
  | .pin k => .outer (.pin k)
  | .port n k =>
    let tag := (g.nodes.lookup n).getD .lam
    if unary tag then .socket n else
      .outer (.port (((kept g).map Prod.fst).idxOf n) (syntaxSlot tag k))

private def endCmp : Endpoint → Endpoint → Ordering
  | .pin k,.pin l => compare k l
  | .pin _,.port .. => .lt
  | .port ..,.pin _ => .gt
  | .port n k,.port m l => (compare n m).then (compare k l)

def ordered (w : Wire) : Wire :=
  if endCmp w.1 w.2 != .gt then w else (w.2,w.1)

def insertWire (x : Wire) : List Wire → List Wire
  | [] => [x]
  | y :: rest => if (endCmp x.1 y.1).then (endCmp x.2 y.2) != .gt then
      x :: y :: rest else y :: insertWire x rest

def unaryIds (g : Net Tag) := (g.nodes.filter (fun n => unary n.2)).map Prod.fst

def projectLinks (g : Net Tag) := g.wires.map fun (u,v) => (projectEnd g u,projectEnd g v)

/-- Syntax incidences of an open physical graph. Suppressing a unary node
    joins the two incident wires. A component consisting solely of a closed
    loop of unary wire has no pin or syntax port and contributes no incidence. -/
def project (g : Net Tag) : Net Tag :=
  let nodes := (kept g).zipIdx.map fun ((_,tag),i) => (i,syntaxTag tag)
  let wires := ((unaryIds g).foldl (fun ws k => suppress k ws) (projectLinks g)).filterMap leave
  ⟨nodes,(wires.map ordered).foldr insertWire []⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Exhaustive native table certificate at the actual ordered boundary.
    The final equality also runs the physical socket surgery and its fresh
    allocation on the open redex, before erasing unary demand. -/
theorem shape_incidence (a b : Tag) (same : Bool) (shape : shapePreserving a b = true)
    (selected : nativeRhs same a b = some rhs) :
    (redex a b).WellFormed nativeSignature (rhsBoundary nativeSignature a b) ∧
      project rhs = project (redex a b) ∧
      project (contract nativeSignature (redex a b) 0 1 a b rhs) = project (redex a b) := by
  cases a <;> cases b <;> first | contradiction | skip
  all_goals cases same <;> cases selected <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The classification is exact for both answers at a fan meeting. In
    particular, LAPP against a negative fan or eraser changes the syntax. -/
theorem shape_iff_project (selected : nativeRhs bit a b = some rhs) :
    shapePreserving a b = true ↔ project rhs = project (redex a b) := by
  cases a <;> cases b <;> cases bit <;> cases selected <;> decide +kernel

theorem native_incidence (a b : Tag) (same : Bool) (admin : administrative a b = true)
    (selected : nativeRhs same a b = some rhs) :
    (redex a b).WellFormed nativeSignature (rhsBoundary nativeSignature a b) ∧
      project rhs = project (redex a b) ∧
      project (contract nativeSignature (redex a b) 0 1 a b rhs) = project (redex a b) :=
  shape_incidence a b same (shape_of_administrative admin) selected

/-- The projected open patch can be attached to either ordered side of any
    surrounding pair with matching auxiliary slots. Attachment uses native
    socket suppression, including when a frame links two auxiliary slots. -/
theorem shape_plug_incidence (g : Net Tag) (i j : Nat) (a b : Tag) (same : Bool)
    (shape : shapePreserving a b = true) (selected : nativeRhs same a b = some rhs) :
    contract nativeSignature g i j a b (project rhs) =
      contract nativeSignature g i j a b (project (redex a b)) := by
  rw [(shape_incidence a b same shape selected).2.1]

theorem plug_incidence (g : Net Tag) (i j : Nat) (a b : Tag) (same : Bool)
    (admin : administrative a b = true) (selected : nativeRhs same a b = some rhs) :
    contract nativeSignature g i j a b (project rhs) =
      contract nativeSignature g i j a b (project (redex a b)) :=
  shape_plug_incidence g i j a b same (shape_of_administrative admin) selected

end S8S10.AffineAdminPatch
