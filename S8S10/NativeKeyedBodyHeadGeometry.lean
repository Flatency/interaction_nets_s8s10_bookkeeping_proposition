import S8S10.NativeKeyedBodyHeads

/-! A seven-node polarized native counterexample to geometric sufficiency.
The physical beta is real, but the Unit fan key is assigned, not recovered
from a compiler/producer history. No compiled reachability is claimed. -/
namespace S8S10.PortOrigin.NativeKeyedBodyHeadGeometry
open NativeBalancedFanRead (rawRead)
open NativeKeyedBodyHeads (Descends)

def net : Net Tag := ⟨[(0,.lam),(1,.lam),(2,.dupPos),(3,.dupNeg),(4,.eraNeg),(5,.app),(6,.lam)],
  [(.pin 0,.port 3 1),(.port 3 0,.port 5 2),(.port 5 0,.port 0 0),
   (.port 5 1,.port 6 0),(.port 6 1,.port 6 2),(.port 0 2,.port 2 0),
   (.port 2 1,.port 3 2),(.port 2 2,.port 1 0),(.port 0 1,.port 4 0),(.port 1 1,.port 1 2)]⟩
def key (_ : Nat) (_ : Tag) : Unit := ()
def empty : FanContext.Context Unit := fun _ => []
def stack (b : Bool) : FanContext.Context Unit := fun _ => [b]
def identity : Term := .lam (.var 0)
def body : Term := .app (.lam identity) identity
def source : Term := .app (.lam body) identity

theorem well_formed : net.WellFormed nativeSignature [.neg] := by decide +kernel
theorem active : ActiveAt nativeSignature net 0 5 .lam .app := by
  unfold ActiveAt Net.HasWire
  decide +kernel
theorem nonidentity : ¬ net.HasWire (.port 0 1) (.port 0 2) := by
  unfold Net.HasWire
  decide +kernel

theorem old_reads : rawRead net key 16 [] empty (.pin 0) = some source ∧
    rawRead net key 16 [0] (stack false) (.port 0 2) = some body ∧
    rawRead net key 16 [] (stack false) (.port 5 1) = some identity := by decide +kernel

/-- Two actual fan moves within the selected body revisit the same APP,
with its stack changed from false to true. No hypothetical cursor jump. -/
theorem revisit : Descends (NativeBalancedFanRead.rawMove net key)
    [0] (stack false) (.port 0 2) [0] (stack true) (.port 3 0) :=
  .follow rfl (.follow rfl .here)

theorem failed_head : NativeKeyedBetaBody.isCut net key 0 [] [] (stack true) (.port 3 0) = false ∧
    NativeBetaBodySubstitution.headKept net 0 5 (.port 3 0) = false := by decide +kernel

/-- Body shape really changes with the returning stack; the new sufficient
hypothesis pinpoints this observed-key difference. -/
theorem observed_difference : () ∈ NativeKeyedObservedKeys.observed net key 16 (stack false) (.port 0 2) ∧
    stack false () ≠ stack true () ∧
    rawRead net key 16 [0] (stack true) (.port 0 2) = some identity ∧
    identity.treeSize < body.treeSize := by decide +kernel

/-- The old outermost frontier stops at the first visit. Its one-step
local-body premise is therefore essential in this nested geometry. -/
theorem outermost_count : NativeKeyedBetaFrontier.count net key 5 16 empty (.pin 0) = 1 := by
  decide +kernel

def oracle : Oracle := fun _ _ _ => false
def before : RefState := ⟨net,[]⟩
def frame : Frame := frameOf oracle before 0 5 .lam .app
def after : RefState := ⟨IdentityBetaContext.after net 0 5,[frame]⟩
theorem fire : RefFire oracle before frame after :=
  .fire active (IdentityBetaContext.native_patch false)

/-- The geometry can make one physical firing develop two *nested*
logical occurrences. This result uses assigned Unit keys, not labelKey. -/
theorem actual_post : rawRead after.net key 16 [] empty (.pin 0) = some identity ∧
    body.instantiate identity ≠ identity := by decide +kernel

theorem two_source_steps : Schedule.Steps Term.Beta 2 source identity :=
  .cons (Term.Beta.contract body identity) (.cons (Term.Beta.contract identity identity) .nil)

/-- The post-read is not obtainable by a single contextual source beta. -/
theorem not_one_source_step : ¬ Term.Beta source identity := by
  intro h
  cases h

end S8S10.PortOrigin.NativeKeyedBodyHeadGeometry
