import S8S10.NativeLamFrontCopyWitness

/-! Exact finite-fuel profiles of the two actual public-boundary readers.
The nine successor cases unfold reader layers, not a bounded sample of terms. -/
namespace S8S10.PortOrigin.NativeLamFrontCopyProfile

open NativeLamRequestRevisitWitness (s3 value)
open NativeLamFrontCopyWitness (s4 Key)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open FanContext (Context)

/-- The old public boundary needs exactly nine reader layers, uniformly
for every incoming keyed stack and every amount of fuel. -/
theorem old_profile (fuel : Nat) (ctx : Context Key) :
    rawRead s3.net (labelKey s3) fuel [] ctx (.pin 0) =
      if 9 ≤ fuel then some value else none := by
  rcases fuel with _ | _ | _ | _ | _ | _ | _ | _ | _ | fuel <;> try rfl
  rw [if_pos (by omega)]
  rfl

/-- The real front=true LAM-copy has the identical exact fuel profile. -/
theorem new_profile (fuel : Nat) (ctx : Context Key) :
    rawRead s4.net (labelKey s4) fuel [] ctx (.pin 0) =
      if 9 ≤ fuel then some value else none := by
  rcases fuel with _ | _ | _ | _ | _ | _ | _ | _ | _ | fuel <;> try rfl
  rw [if_pos (by omega)]
  rfl

/-- Equality holds at every common fuel, including all insufficient fuels. -/
theorem boundary_read_eq (fuel : Nat) (ctx : Context Key) :
    rawRead s3.net (labelKey s3) fuel [] ctx (.pin 0) =
      rawRead s4.net (labelKey s4) fuel [] ctx (.pin 0) :=
  (old_profile fuel ctx).trans (new_profile fuel ctx).symm

end S8S10.PortOrigin.NativeLamFrontCopyProfile
