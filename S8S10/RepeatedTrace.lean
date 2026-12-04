import S8S10.PortOriginTrace
import S8S10.RepeatedSource

namespace S8S10.RepeatedTrace

open PortOrigin.Trace
/-- The outer application and the two calls to f are native APPs. Keeping the
    shared inner application frozen lets its two branch copies be inspected. -/
def placement : Placement := fun p =>
  p == [] || p == [.fn,.body,.body,.fn,.arg] || p == [.fn,.body,.body,.arg]

def initial : RefState := ⟨compileRoot placement PortOrigin.RepeatedSource.source, []⟩

/-- Both calls execute the beta of a freshly copied λt. In the canonical
    schedule, the function and then the argument of the shared redex are copied.
    Finally the body (x x) is copied, exposing both copies of each use socket. -/
def canonicalMoves : List Move :=
  [⟨2,1,.lam,.app⟩, ⟨11,10,.lam,.dupNeg⟩,
   ⟨18,6,.lam,.app⟩, ⟨19,8,.lam,.app⟩, ⟨12,21,.lapp,.dupNeg⟩,
   ⟨13,25,.lam,.dupNeg⟩, ⟨16,24,.lam,.dupNeg⟩, ⟨14,29,.lapp,.dupNeg⟩]

/-- The other physical call returns first, and the argument I is copied before λx. -/
def alternateMoves : List Move :=
  [⟨2,1,.lam,.app⟩, ⟨11,10,.lam,.dupNeg⟩,
   ⟨19,8,.lam,.app⟩, ⟨18,6,.lam,.app⟩, ⟨12,21,.lapp,.dupNeg⟩,
   ⟨16,24,.lam,.dupNeg⟩, ⟨13,25,.lam,.dupNeg⟩, ⟨14,33,.lapp,.dupNeg⟩]

def canonical := runScript initial canonicalMoves
def alternate := runScript initial alternateMoves

theorem canonical_reachable (o : Oracle) : Schedule.Steps (RefStep o) 8 initial canonical :=
  script_reachable o _ canonicalMoves (by decide +kernel)

theorem alternate_reachable (o : Oracle) : Schedule.Steps (RefStep o) 8 initial alternate :=
  script_reachable o _ alternateMoves (by decide +kernel)

private def calls (r : RefState) := (r.past.reverse.filter fun f =>
  f.action.positive == .lam && f.action.negative == .app).map fun f => (f.positiveId,f.negativeId)

theorem physical_betas :
    calls canonical = [(2,1),(18,6),(19,8)] ∧
    calls alternate = [(2,1),(19,8),(18,6)] ∧
    (canonical.past ++ alternate.past).all (fun f => f.action.pairing.isNone) = true := by
  decide +kernel

private instance (g : Net Tag) (u v : Endpoint) : Decidable (g.HasWire u v) := by
  unfold Net.HasWire
  infer_instance

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt
  infer_instance

/-- The initial argument I is a single node. Both x occurrences are consumed
    by distinct slots on a single source LAPP and one binary input use tree. -/
theorem input_geometry :
    initial.net.HasWire (.port 12 1) (.port 16 0) ∧
    initial.net.HasWire (.port 16 1) (.port 16 2) ∧
    initial.net.HasWire (.port 13 1) (.port 15 0) ∧
    initial.net.HasWire (.port 15 1) (.port 14 2) ∧
    initial.net.HasWire (.port 15 2) (.port 14 1) ∧
    initial.net.HasWire (.port 10 1) (.port 6 0) ∧
    initial.net.HasWire (.port 10 2) (.port 8 0) := by decide +kernel

/-- A source LAPP consumes its function at slot 2 and argument at slot 1. -/
def useSlot (arg : Bool) : Nat := if arg then 1 else 2

/-- At the end of this prefix both calls have returned; the caller's surviving
    wire locates its inner redex. The corresponding argument is one copy of the
    original I, and each x is a particular slot on the copied body of λx. -/
structure ReturnedCall (r : RefState) (callIndex : Bool) (xLam argLam : Nat) : Prop where
  contextWire : r.net.HasWire (if callIndex then .port 4 1 else .port 5 1)
    (.port (22 + index callIndex) 0)
  functionWire : r.net.HasWire (.port (22 + index callIndex) 2) (.port xLam 0)
  argumentWire : r.net.HasWire (.port (22 + index callIndex) 1) (.port argLam 0)
  bodyWire : r.net.HasWire (.port xLam 2) (.port (34 + index callIndex) 0)
  functionUse : r.net.HasWire (.port (34 + index callIndex) 2) (.port 37 (slot callIndex))
  argumentUse : r.net.HasWire (.port (34 + index callIndex) 1) (.port 36 (slot callIndex))

theorem canonical_calls (b : Bool) :
    ReturnedCall canonical b (26 + index b) (30 + index b) := by
  cases b <;> constructor <;> decide +kernel

theorem alternate_calls (b : Bool) :
    ReturnedCall alternate b (30 + index b) (26 + index b) := by
  cases b <;> constructor <;> decide +kernel

/-- Branch j of the original x use fork leads to a front whose two ordered
    auxiliaries lead to the actual sockets in returned calls zero and one. -/
theorem duplicated_use_sockets (alternateOrder arg callNumber : Bool) :
    let r := if alternateOrder then alternate else canonical
    let front := if arg then 36 else 37
    r.net.HasWire (.port 15 (slot arg)) (.port front 0) ∧
    r.net.HasWire (.port front (slot callNumber)) (.port (34 + index callNumber) (useSlot arg)) := by
  cases alternateOrder <;> cases arg <;> cases callNumber <;> decide +kernel

theorem simultaneous_meetings :
    ActiveAt nativeSignature canonical.net 28 15 .dupPos .dupNeg ∧
    ActiveAt nativeSignature canonical.net 32 33 .dupPos .dupNeg ∧
    ActiveAt nativeSignature alternate.net 32 15 .dupPos .dupNeg ∧
    ActiveAt nativeSignature alternate.net 28 29 .dupPos .dupNeg := by decide +kernel

theorem wellFormed :
    initial.net.WellFormed nativeSignature [.neg] ∧
    canonical.net.WellFormed nativeSignature [.neg] ∧
    alternate.net.WellFormed nativeSignature [.neg] := by decide +kernel

end S8S10.RepeatedTrace
