import S8S10.IdentityPhysicalOutcomes
import S8S10.SourceTableCopyHorizon

namespace S8S10.PortOrigin.IdentityPhysicalCopyBound

open Schedule (Trace)
open FrontCopyMachine (implementation machine)
open FrontCopyFanHistory (compareRequests)
open IdentityPhysicalSpine (address compiled fees)
open FrontCopyAddressReplay (image)
open IdentitySpineDriver (spine)
open IdentitySpineComposition (operandPlacement)
open AffinePotential (copies copiesSyntaxOrComm)
open SourceTableCopyHorizon (stage)

private def copyCharge (c : Charge) := c.commit.any copiesSyntaxOrComm

private theorem count (cs : List Charge) : cs.countP copyCharge = copies (cs.filterMap Charge.commit) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases v : c.commit <;> simp [copyCharge,List.countP_cons,copies,v] at ih ⊢ <;> exact ih

/-- The driver cofinality theorem turns a pointwise bound on the checkpoint
    series into a bound on all native prefixes, with the same number. -/
def StageBound (A : Placement) (t : Term) (b : Nat) :=
  ∀ h, copies ((stage A t h).frames.map Frame.action) ≤ b

private theorem stage_iff (A : Placement) (ct : t.Closed) (b : Nat) : StageBound A t b ↔
    ∀ {cs h}, Trace (Fire machine) cs (compiled A t) h → cs.countP copyCharge ≤ b := by
  let sim := FrontCopyFanRefinement.refinement
  constructor
  · intro bound cs h tr
    obtain ⟨z,_,lift⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) tr (start implementation A t ct) rfl
    obtain ⟨fs,r,path,paid,_⟩ := sim.project (sim.initial A t ct) lift
    rw [count,paid]
    exact Nat.le_trans (SourceTableCopyHorizon.copy_le
      (ExecutableProducerSchedule.horizon ct A fs.length path (Nat.le_refl _))) (bound _)
  · intro bound h
    obtain ⟨cs,_,lift,paid,_⟩ := sim.replayTrace (stage A t h).path (sim.initial A t ct)
    rw [← paid,← count]
    exact bound (PhysicalDriverOutcome.forget lift)

private theorem no_copy (k : Nat) (A : Placement) : (fees k A).countP copyCharge = 0 := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    have rest := ih (IdentitySpineComposition.inner A)
    cases mode : A [] <;> simpa [fees,IdentitySpineComposition.actions,
      IdentitySpineComposition.headActions,mode,copyCharge,copiesSyntaxOrComm,List.countP_cons,actionOf] using rest

/-- Every fixed copy budget transfers in both directions. A delayed wrapper
    has only beta or demand charges; its residual therefore cannot account
    for any of the operand's syntax copies or COMM events. -/
theorem bound_iff (k : Nat) (A : Placement) (ct : t.Closed) (b : Nat) :
    StageBound A (spine k t) b ↔ StageBound (operandPlacement k A) t b := by
  rw [stage_iff A (IdentitySpineDriver.closed ct k),stage_iff _ ct]
  constructor
  · intro bound cs u operand
    have run := (IdentityPhysicalSpine.expose k A ct).append
      (FrontCopyAddressReplay.forward (IdentityPhysicalSpine.address_inj k) operand)
    simpa only [List.countP_append,no_copy,Nat.zero_add] using bound run
  · intro bound cs z path
    obtain ⟨u,rest,delay,operand,_,perm,_,short,_,_⟩ := IdentityPhysicalOutcomes.align k A ct path
    have same := perm.countP_congr (p := copyCharge) (p' := copyCharge) (fun _ _ => rfl)
    have zero := short.countP_le (p := copyCharge)
    rw [no_copy] at zero
    simp only [List.countP_append,no_copy,Nat.zero_add,Nat.le_zero.mp zero,Nat.add_zero] at same
    exact same ▸ bound operand

end S8S10.PortOrigin.IdentityPhysicalCopyBound
