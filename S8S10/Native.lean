import S8S10.Interaction

namespace S8S10

namespace Native

private def p := Endpoint.port
private def pin := Endpoint.pin

/-- Reconnect corresponding auxiliary sockets directly (β, ANN or NF wave cancellation). -/
private def annihilate (arity : Nat) : Net Tag :=
  ⟨[], (List.range arity).map fun i => (pin i, pin (arity+i))⟩

/-- Propagate an eraser, duplicator or NF demand. `left` locates it in the positive/negative pair.
    The rectangular middle wires connect auxiliary slot j of copy i to slot i of front j. -/
private def spread (left : Bool) (moving object : Tag) (front : Polarity → Tag) : Net Tag := Id.run do
  let m := moving.aux.length
  let k := object.aux.length
  let is := List.range m
  let js := List.range k
  let copies := is.map fun i => (i, object)
  let fronts := object.aux.zipIdx.map fun (sign, j) => (m+j, front sign)
  let toCopies := is.map fun i => (pin (if left then i else k+i), p i 0)
  let toFronts := js.map fun j => (pin (if left then m+j else j), p (m+j) 0)
  let grid := is.flatMap fun i => js.map fun j => (p i (j+1), p (m+j) (i+1))
  return ⟨copies ++ fronts, toCopies ++ toFronts ++ grid⟩

/-- True consumers activate exactly one frozen application. The consumer retains its auxiliaries. -/
private def rotate (consumer : Tag) : Net Tag :=
  ⟨[(0, .app), (1, consumer)],
    [(pin 0, p 0 1), (pin 1, p 0 0), (p 1 0, p 0 2)] ++
      (List.range consumer.aux.length).map (fun i => (pin (2+i), p 1 (1+i)))⟩

end Native

/-- The ten-label pure fragment of draft 0.12.0, oriented positive/negative.
    Only DUP+ × DUP− reads `same`. Values returned are open nets of auxiliary sockets. -/
def nativeRhs (same : Bool) (a b : Tag) : Option (Net Tag) := Id.run do
  if a.principal != .pos || b.principal != .neg then return none
  let erase := fun (s : Polarity) => if s == .pos then Tag.eraPos else Tag.eraNeg
  let dup := fun (s : Polarity) => if s == .pos then Tag.dupPos else Tag.dupNeg
  let wave := fun (s : Polarity) => if s == .pos then Tag.nfrcPos else Tag.nfrcNeg
  if a == .eraPos then return some (Native.spread true a b erase)
  if b == .eraNeg then return some (Native.spread false b a erase)
  if a == .dupPos && b == .dupNeg && same then return some (Native.annihilate 2)
  if a == .dupPos then return some (Native.spread true a b dup)
  if b == .dupNeg then return some (Native.spread false b a dup)
  match a, b with
  | .lapp, c => return some (Native.rotate c)
  | .lam, .app => return some (Native.annihilate 2)
  | .lam, .frc => return some ⟨[(0, .lam)],
      [(.port 0 0, .pin 2), (.port 0 1, .pin 0), (.port 0 2, .pin 1)]⟩
  | .nfrcPos, .nfrcNeg => return some (Native.annihilate 1)
  | .lam, .nfrcNeg => return some (Native.spread false b a wave)
  | .nfrcPos, c => return some (Native.spread true a c wave)
  | _, _ => return none

theorem oracle_irrelevant_off_fans (a b : Tag) (h : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    nativeRhs false a b = nativeRhs true a b := by
  cases a <;> cases b <;> first | rfl | simp_all

theorem nativeRhs_total (a b : Tag) (ha : a.principal = .pos) (hb : b.principal = .neg)
    (same : Bool) : (nativeRhs same a b).isSome = true := by
  cases same <;> cases a <;> cases b <;> first | rfl | contradiction | cases ha | cases hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem nativeRhs_valid (a b : Tag) (same : Bool) (rhs : Net Tag)
    (h : nativeRhs same a b = some rhs) : ValidRHS nativeSignature a b rhs := by
  have allPatches : (nativeRhs same a b).all
      (fun patch => patch.wellFormedB nativeSignature (rhsBoundary nativeSignature a b)) = true := by
    cases same <;> cases a <;> cases b <;> decide +kernel
  rw [h] at allPatches
  exact allPatches

end S8S10
