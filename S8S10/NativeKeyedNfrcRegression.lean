import S8S10.NativeKeyedBetaNfrcTrace
import S8S10.NativeAnnLastRetained
import S8S10.DemandSkeletonTransport

/-! One directed, compiler-reachable NFRC cancellation while ordinary
reading is blocked. Only the old keyed read is computed. -/
namespace S8S10.PortOrigin.NativeKeyedNfrc.Regression
open NativeAnnLastWitness NativeBalancedFanRead

def c0 := s2
def a0 := frameOf oracle c0 1 0 .lam .nfrcNeg
def c1 := advance c0 1 0 .lam .nfrcNeg
def a1 := frameOf oracle c1 2 18 .lam .nfrcNeg
def c2 := advance c1 2 18 .lam .nfrcNeg
def a2 := frameOf oracle c2 3 21 .lam .nfrcNeg
def c3 := advance c2 3 21 .lam .nfrcNeg
def a3 := frameOf oracle c3 17 7 .nfrcPos .app
def c4 := advance c3 17 7 .nfrcPos .app
def a4 := frameOf oracle c4 27 6 .nfrcPos .app
def c5 := advance c4 27 6 .nfrcPos .app
def a5 := frameOf oracle c5 30 24 .nfrcPos .nfrcNeg
def c6 := advance c5 30 24 .nfrcPos .nfrcNeg
def a6 := frameOf oracle c6 12 8 .lam .app
def c7 := advance c6 12 8 .lam .app

theorem fire0 : RefFire oracle c0 a0 c1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle c1 a1 c2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle c2 a2 c3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire3 : RefFire oracle c3 a3 c4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire4 : RefFire oracle c4 a4 c5 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire5 : RefFire oracle c5 a5 c6 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire6 : RefFire oracle c6 a6 c7 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem pretrace : Schedule.Trace (RefFire oracle) [f0,f1,a0,a1,a2,a3,a4] s0 c5 :=
  .cons NativeAnnLastWitness.fire0 (.cons NativeAnnLastWitness.fire1
    (.cons fire0 (.cons fire1 (.cons fire2 (.cons fire3 (.cons fire4 .nil))))))

theorem reachable : Schedule.Trace (RefFire oracle) [f0,f1,a0,a1,a2,a3,a4,a5,a6] s0 c7 :=
  pretrace.append (.cons fire5 (.cons fire6 .nil))

theorem wf : c5.net.WellFormed nativeSignature [.neg] :=
  reference_compiled_wellFormed closed pretrace.steps

theorem blocked : Blocked (DemandTransparentRead.view c5.net) (.pin 0) :=
  .abstraction rfl (.abstraction rfl (.abstraction rfl (.follow rfl (.follow rfl
    (.left rfl (.right rfl (.follow rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl)))))))))))

theorem old_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt c5.net fuel env (.pin 0) = none :=
  blocked.transparent fuel env

theorem old_keyed : rawRead c5.net (NativeRetainedFanNames.labelKey c5)
    90 [] (fun _ => []) (.pin 0) = some afterFirstSource := by decide +kernel

/-- Derived by the universal physical theorem, without calculating the
post-keyed read or assuming any ordinary old read. -/
theorem post_keyed : rawRead c6.net (NativeRetainedFanNames.labelKey c6)
    90 [] (fun _ => []) (.pin 0) = some afterFirstSource :=
  fire_forward wf fire5 rfl old_keyed

theorem post_unreadable : ¬ DemandTransparentRead.ReadsRoot c6.net t := by
  intro hit
  have prior := (DemandSkeletonTransport.read_iff (.cons fire5 .nil) wf
    (by intro f mem; cases List.mem_singleton.mp mem; rfl)).mpr hit
  obtain ⟨fuel,read⟩ := prior
  rw [old_unreadable] at read
  contradiction

private theorem residual : NativeKeyedUseFrontier.Residual c6.net
    (NativeRetainedFanNames.labelKey c6) 12 8 90 [] (fun _ => []) (.pin 0) := by decide +kernel
private theorem nondirect : ¬ c6.net.HasWire (.port 12 1) (.port 12 2) := by
  unfold Net.HasWire
  decide +kernel
private theorem count : NativeKeyedBetaFrontier.count c6.net
    (NativeRetainedFanNames.labelKey c6) 8 90 (fun _ => []) (.pin 0) = 1 := by decide +kernel

/-- Two physical firings: cancellation contributes zero, this beta one.
Only old beta body support is checked; the final term and read are derived. -/
theorem cancel_beta : ∃ u fuel, Schedule.Steps Term.Beta 1 afterFirstSource u ∧
    rawRead c7.net (NativeRetainedFanNames.labelKey c7) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedBetaNfrcTrace.cancel_then_beta wf fire5 rfl fire6 rfl nondirect old_keyed residual
  simpa only [a6,frameOf,count] using result

end S8S10.PortOrigin.NativeKeyedNfrc.Regression
