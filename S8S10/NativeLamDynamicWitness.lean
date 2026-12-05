import S8S10.NativeLamDynamicLeaf
import S8S10.NativeLamFrontIdentityWitness
import S8S10.NativeLamFrontCopyWitness

namespace S8S10.PortOrigin.NativeLamDynamicWitness

open FanContext (Context)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open NativeLamDynamicCheck (Check)
open NativeLamDynamicRead (boundary_forward)

abbrev Key := Option LampingReadbackConstruction.ForkKey

/-- Delta K revisits the copied owner, but its only variable query is the
retained owner 9. Hence the old-tree check imposes no copied-binder Choice. -/
theorem deltaK_checked (ctx : Context Key) :
    Check NativeLamRequestRevisitWitness.s3 NativeLamFrontCopyWitness.f3
      9 [] (.pin 0,ctx) := by
  change True
  trivial

/-- The identity example really reaches a copied-binder leaf. The dynamic
frame records old 6 paired with new 12, selected by the actual false head. -/
theorem identity_checked (ctx : Context Key) :
    Check NativeLamFrontIdentityWitness.s3 NativeLamFrontIdentityWitness.targetFrame
      4 [] (.pin 0,ctx) := by
  change NativeLamDynamicFrames.Choice NativeLamFrontIdentityWitness.targetFrame [(6,12)] false
  decide

/-- Re-entry is allowed: the generic public theorem transfers the real
root read of delta K without a NoReentry or front=false premise. -/
theorem deltaK_transferred (ctx : Context Key) :
    ∃ fuel, rawRead NativeLamFrontCopyWitness.s4.net (labelKey NativeLamFrontCopyWitness.s4)
      fuel [] ctx (.pin 0) = some NativeLamRequestRevisitWitness.value :=
  boundary_forward NativeLamChainWitness.closed NativeLamRequestRevisitWitness.pre3
    NativeLamFrontCopyWitness.fire3 NativeLamFrontCopyWitness.copy_action
    (NativeLamRequestRevisitWitness.boundary_read ctx) (deltaK_checked ctx)

/-- The same public theorem transfers a front=true copied-binder query;
its only semantic inputs are the old root read and the computed Check. -/
theorem identity_transferred (ctx : Context Key) :
    ∃ fuel, rawRead NativeLamFrontIdentityWitness.s4.net (labelKey NativeLamFrontIdentityWitness.s4)
      fuel [] ctx (.pin 0) = some (.lam (.var 0)) :=
  boundary_forward NativeLamFrontIdentityWitness.closed NativeLamFrontIdentityWitness.pre3
    NativeLamFrontIdentityWitness.targetFire NativeLamFrontIdentityWitness.target_action
    (NativeLamFrontIdentityWitness.old_root_read ctx) (identity_checked ctx)

/-- A local mismatched head is rejected although the old binder reads.
This context is not claimed to arise on the successful public-root trace. -/
theorem identity_wrong_checked (ctx : Context Key) :
    ¬ Check NativeLamFrontIdentityWitness.s3 NativeLamFrontIdentityWitness.targetFrame
      1 [(6,12)] (.port 6 2,FanContext.push (some NativeLamFrontIdentityWitness.requestKey) true ctx) := by
  change ¬ NativeLamDynamicFrames.Choice NativeLamFrontIdentityWitness.targetFrame [(6,12)] true
  decide

/-- On the actual installed wire, that wrong local head selects binder13
while the current environment contains only12. Failure holds for all fuel;
it is a local confusion witness, not a root-preservation counterexample. -/
theorem identity_wrong_local (ctx : Context Key) (fuel : Nat) :
    rawRead NativeLamFrontIdentityWitness.s3.net (labelKey NativeLamFrontIdentityWitness.s3)
      1 [6] (FanContext.push (some NativeLamFrontIdentityWitness.requestKey) true ctx) (.port 6 2) =
        some (.var 0) ∧
    rawRead NativeLamFrontIdentityWitness.s4.net (labelKey NativeLamFrontIdentityWitness.s4)
      fuel [12] (FanContext.push (some NativeLamFrontIdentityWitness.requestKey) true ctx) (.port 15 0) = none := by
  refine ⟨NativeLamFrontIdentityWitness.copied_binder_read _,?_⟩
  exact NativeLamDynamicLeaf.wrong_head_fails
    NativeLamFrontIdentityWitness.closed NativeLamFrontIdentityWitness.pre3
    NativeLamFrontIdentityWitness.targetFire NativeLamFrontIdentityWitness.target_action
    (b := false) (frames := [(6,12)])
    (NativeLamDynamicFrames.Valid.cons (.copied false) .nil) (by decide)
    NativeLamFrontIdentityWitness.body_wire
    (NativeLamChainPorts.route_old_body NativeLamFrontIdentityWitness.targetFrame) ctx fuel

end S8S10.PortOrigin.NativeLamDynamicWitness
