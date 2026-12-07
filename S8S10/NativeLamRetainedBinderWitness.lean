import S8S10.NativeLamRetainedBinderRead
import S8S10.NativeLamFrontCopyWitness

/-! The actual compiled delta-K read belongs to the retained-binder class.
Its front=true request and copied owner are both revisited, but the only
terminal variable query is retained owner 9. The old successful fuel excludes
truncation; the new behavior is supplied entirely by the general theorem. -/
namespace S8S10.PortOrigin.NativeLamRetainedBinderWitness

open NativeLamRequestRevisitWitness (Key s3 value)
open NativeLamFrontCopyWitness (f3 s4)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawRead)
open NativeLamRetainedBinderRead (OnlyRetainedBinders)
open FanContext (Context)

/-- Kernel reduction of the actual nine-layer old read leaves the concrete
retained-owner test 9 != 6, uniformly in the entire initial fan context. -/
theorem old_only_retained (ctx : Context Key) :
    OnlyRetainedBinders s3 f3 9 (.pin 0,ctx) := by
  change (9 : Nat) ≠ 6
  decide

/-- Actual new root success follows from old success and the old-tree
binder test, with no supplied new path, index equality or dynamic Check. -/
theorem root_transferred (ctx : Context Key) :
    ∃ fuel, rawRead s4.net (labelKey s4) fuel [] ctx (.pin 0) = some value :=
  NativeLamRetainedBinderRead.boundary_forward NativeLamChainWitness.closed
    NativeLamRequestRevisitWitness.pre3 NativeLamFrontCopyWitness.fire3
    NativeLamFrontCopyWitness.copy_action
    (NativeLamRequestRevisitWitness.boundary_read ctx) (old_only_retained ctx)

end S8S10.PortOrigin.NativeLamRetainedBinderWitness
