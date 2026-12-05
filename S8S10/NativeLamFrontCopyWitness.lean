import S8S10.NativeLamRequestRevisitWitness
import S8S10.NativeLamFramePositions

/-! Execute the pending front=true LAM-copy in the fixed compiled delta-K
revisit example. Every key is the actual retained-history key. -/
namespace S8S10.PortOrigin.NativeLamFrontCopyWitness

open NativeLamChainWitness (oracle source advance closed f0 f1 fire0 fire1)
open NativeLamRequestRevisitWitness (s3 f2 fire2 pre3 requestKey value)
open NativeRetainedFanNames (labelKey record)
open NativeBalancedFanRead (rawMove rawRead positions setStack)
open FanContext (Context push)
open LampingReadbackConstruction (ForkKey fork)
abbrev Key := Option ForkKey

def f3 := frameOf oracle s3 6 11 .lam .dupNeg
def s4 := advance s3 6 11 .lam .dupNeg

/-- The actual requested event, not an assumed post-state. -/
theorem fire3 : RefFire oracle s3 f3 s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem copy_action : f3.action = NativeLamCopyPorts.lambdaCopy := rfl

theorem no_pairing : f3.action.pairing = none := rfl

theorem pre4 : Schedule.Steps (RefStep oracle) 4 (refInit (fun _ => true) source) s4 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ (.cons ⟨f3,fire3⟩ .nil)))

/-- The old retained positive fan and both newly installed fronts all
really decode to this same key with flag true. No test annotation is used. -/
theorem actual_keys :
    (record s4 10 .dupPos).bind fork = some (requestKey,true) ∧
    (record s4 14 .dupPos).bind fork = some (requestKey,true) ∧
    (record s4 15 .dupNeg).bind fork = some (requestKey,true) := ⟨rfl,rfl,rfl⟩

theorem retained_key : labelKey s4 10 .dupPos = labelKey s3 10 .dupPos := rfl

/-- Each installed endpoint on the actual boundary-to-binder path. -/
theorem installed_mates :
    Readback.mate s4.net (.pin 0) = some (.port 0 1) ∧
    Readback.mate s4.net (.port 0 0) = some (.port 12 0) ∧
    Readback.mate s4.net (.port 12 2) = some (.port 15 1) ∧
    Readback.mate s4.net (.port 15 0) = some (.port 10 0) ∧
    Readback.mate s4.net (.port 10 1) = some (.port 9 0) ∧
    Readback.mate s4.net (.port 9 2) = some (.port 13 0) ∧
    Readback.mate s4.net (.port 13 2) = some (.port 15 2) ∧
    Readback.mate s4.net (.port 10 2) = some (.port 9 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev move := rawMove s4.net (labelKey s4)

theorem boundary (ctx : Context Key) : move (.pin 0) ctx = (.follow (.port 0 0),ctx) := rfl

theorem first_owner (ctx : Context Key) : move (.port 0 0) ctx = (.abstraction 12,ctx) := rfl

theorem body_enter (b : Bool) (ctx : Context Key) :
    move (.port (12+b.toNat) 2) ctx =
      (.follow (.port 15 0),push (some requestKey) b ctx) := by
  cases b <;> rfl

private theorem pop_push (b : Bool) (ctx : Context Key) :
    setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey)) = ctx := by
  funext key
  by_cases same : key = some requestKey <;> simp [setStack,push,same]

/-- The retained positive fan consumes exactly the bit just introduced by
the appropriate new body front, restoring the original incoming context. -/
theorem dispatch (b : Bool) (ctx : Context Key) :
    move (.port 15 0) (push (some requestKey) b ctx) =
      (.follow (.port 10 (if b then 2 else 1)),ctx) := by
  have layer : move (.port 15 0) (push (some requestKey) b ctx) =
      (.follow (.port 10 (if b then 2 else 1)),
        setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey))) := by
    cases b <;> rfl
  simpa only [pop_push] using layer

theorem middle_owner (ctx : Context Key) : move (.port 10 1) ctx = (.abstraction 9,ctx) := rfl

theorem second_owner (ctx : Context Key) : move (.port 9 2) ctx = (.abstraction 13,ctx) := rfl

theorem terminal_binder (ctx : Context Key) : move (.port 10 2) ctx = (.binder 9,ctx) := rfl

/-- The same keyed reader and actual new keys succeed at the original
internal root with the same exact fuel and value as before the firing. -/
theorem root_read (ctx : Context Key) :
    rawRead s4.net (labelKey s4) 8 [] ctx (.port 0 0) = some value := rfl

/-- The public source boundary pin, including its ordinary demand wrapper. -/
theorem boundary_read (ctx : Context Key) :
    rawRead s4.net (labelKey s4) 9 [] ctx (.pin 0) = some value := rfl

/-- The repeated old physical owner becomes two different dynamic copies.
The queried binder is still owner 9 at exactly de Bruijn index 1. -/
theorem terminal_indices (env : List Nat) :
    positions (6::9::6::env) 9 = positions (13::9::12::env) 9 := rfl

theorem empty_outer_indices : positions [6,9,6] 9 = [1] ∧ positions [13,9,12] 9 = [1] :=
  ⟨rfl,rfl⟩

/-- Static substitution of physical owner IDs cannot encode this dynamic
correspondence: the two visits to owner 6 have different new owners. -/
theorem no_static_owner_map : ¬ ∃ rename : Nat → Nat,
    List.map rename [6,9,6] = [13,9,12] := by
  exact NativeLamFramePositions.deltaK_not_owner_function

end S8S10.PortOrigin.NativeLamFrontCopyWitness
