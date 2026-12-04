import S8S10.NativeKeyedAdminTrace
import S8S10.NativeKeyedNfrcRegression

namespace S8S10.PortOrigin.NativeKeyedAdmin.Regression
open NativeBalancedFanRead (rawRead)
open NativeAnnLastWitness (oracle source afterFirstSource advance Blocked)

/-- Reuse the previous five actual propagation events. The post-keyed read
is now derived, not imported from that example's computed old read. -/
theorem propagation : ∃ fuel, rawRead NativeKeyedNfrc.Regression.c5.net
    (NativeRetainedFanNames.labelKey NativeKeyedNfrc.Regression.c5)
    fuel [] (fun _ => []) (.pin 0) = some afterFirstSource := by
  let run : Schedule.Trace (RefFire oracle)
      [NativeKeyedNfrc.Regression.a0,NativeKeyedNfrc.Regression.a1,NativeKeyedNfrc.Regression.a2,
       NativeKeyedNfrc.Regression.a3,NativeKeyedNfrc.Regression.a4]
      NativeKeyedNfrc.Regression.c0 NativeKeyedNfrc.Regression.c5 :=
    .cons NativeKeyedNfrc.Regression.fire0 (.cons NativeKeyedNfrc.Regression.fire1
      (.cons NativeKeyedNfrc.Regression.fire2 (.cons NativeKeyedNfrc.Regression.fire3
        (.cons NativeKeyedNfrc.Regression.fire4 .nil))))
  have wf := NativeAnnLastWitness.fire1.wellFormed
    (NativeAnnLastWitness.fire0.wellFormed (compileRoot_wellFormed _ _ NativeAnnLastWitness.closed))
  apply (NativeKeyedAdminTrace.controls wf run ?_).mp
    ⟨40,NativeAnnLastRetained.checkpoints .copy⟩
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Same closed source, with exactly its inner function application frozen.
This exposes a real LAPP x APP rotation after the original beta and copy. -/
def placement : Placement := fun p => p != [.body,.body,.body,.fn,.body,.fn]
def r0 : RefState := refInit placement source
def b0 := frameOf oracle r0 5 4 .lam .app
def r1 := advance r0 5 4 .lam .app
def b1 := frameOf oracle r1 11 10 .lam .dupNeg
def r2 := advance r1 11 10 .lam .dupNeg
def b2 := frameOf oracle r2 7 6 .lapp .app
def r3 := advance r2 7 6 .lapp .app

theorem fire0 : RefFire oracle r0 b0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle r1 b1 r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle r2 b2 r3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem reachable : Schedule.Trace (RefFire oracle) [b0,b1,b2] (refInit placement source) r3 :=
  .cons fire0 (.cons fire1 (.cons fire2 .nil))

theorem wf : r2.net.WellFormed nativeSignature [.neg] :=
  fire1.wellFormed (fire0.wellFormed (compileRoot_wellFormed placement source NativeAnnLastWitness.closed))

theorem blocked : Blocked (DemandTransparentRead.view r2.net) (.pin 0) :=
  .follow rfl (.abstraction rfl (.abstraction rfl (.abstraction rfl
    (.left rfl (.right rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl)))))))))

theorem old_unreadable (fuel : Nat) (env : List Nat) : DemandTransparentRead.readAt r2.net fuel env (.pin 0) = none :=
  blocked.transparent fuel env

theorem old_keyed : rawRead r2.net (NativeRetainedFanNames.labelKey r2)
    60 [] (fun _ => []) (.pin 0) = some afterFirstSource := by decide +kernel

/-- Actual new IDs and rotated slots; no post-read computation. -/
theorem rotation_keyed : ∃ fuel, rawRead r3.net (NativeRetainedFanNames.labelKey r3)
    fuel [] (fun _ => []) (.pin 0) = some afterFirstSource :=
  (fire_root_equiv wf fire2 rfl).mp ⟨60,old_keyed⟩

theorem rotation_unreadable : ¬ DemandTransparentRead.ReadsRoot r3.net t := by
  intro hit
  have prior := (DemandSkeletonTransport.read_iff (.cons fire2 .nil) wf
    (by intro f mem; cases List.mem_singleton.mp mem; rfl)).mpr hit
  obtain ⟨fuel,read⟩ := prior
  rw [old_unreadable] at read
  contradiction

/-- A legal native FRC example (not claimed compiler-reachable): binder 1
is reallocated to the fresh ID 2. The general theorem handles its indices. -/
def lamFrc : RefState := ⟨⟨[(0,.frc),(1,.lam)],
  [(.pin 0,.port 0 1),(.port 0 0,.port 1 0),(.port 1 1,.port 1 2)]⟩,[]⟩
def frcFrame := frameOf oracle lamFrc 1 0 .lam .frc
def afterFrc := advance lamFrc 1 0 .lam .frc

theorem frc_fire : RefFire oracle lamFrc frcFrame afterFrc := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem frc_keyed : ∃ fuel, rawRead afterFrc.net (NativeRetainedFanNames.labelKey afterFrc)
    fuel [] (fun _ => []) (.pin 0) = some (.lam (.var 0)) := by
  have wf : lamFrc.net.WellFormed nativeSignature [.neg] := by decide +kernel
  have old : rawRead lamFrc.net (NativeRetainedFanNames.labelKey lamFrc)
      4 [] (fun _ => []) (.pin 0) = some (.lam (.var 0)) := by decide +kernel
  exact (fire_root_equiv wf frc_fire rfl).mp ⟨4,old⟩

end S8S10.PortOrigin.NativeKeyedAdmin.Regression
