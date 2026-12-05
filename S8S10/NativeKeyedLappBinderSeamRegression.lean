import S8S10.NativeKeyedLappBinderSeam
import S8S10.NativeKeyedLappCopyRegression

namespace S8S10.PortOrigin.NativeKeyedLappBinderSeam.Regression
open NativeKeyedLappCopy.Regression
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)
open FanContext (Context)

private abbrev Key := Option LampingReadbackConstruction.ForkKey

/-- In the actual copied frozen body h z, both copies still read the
retained h owner through their function branch, with the same selected
bit, even though the two newborn negative fronts share that key. -/
theorem actual_function (b : Bool) (ctx : Context Key) (env : List Nat) :
    ∃ oldEnd newEnd oldCtx newCtx,
      Descends (rawMove r2.net (labelKey r2)) env ctx (.port (8+b.toNat) 2) env oldCtx oldEnd ∧
      Descends (rawMove r3.net (labelKey r3)) env ctx (.port (8+b.toNat) 2) env newCtx newEnd ∧
      (rawMove r2.net (labelKey r2) oldEnd oldCtx).1 = .binder 1 ∧
      (rawMove r3.net (labelKey r3) newEnd newCtx).1 = .binder 1 ∧
      (oldCtx (some originKey)).head? = some b ∧ (newCtx (some originKey)).head? = some b := by
  have wf := reference_compiled_wellFormed closed pretrace.steps
  have pair : ActiveAt nativeSignature r2.net 7 11 .lapp .dupNeg := by
    unfold ActiveAt Net.HasWire; decide +kernel
  have owner : (1,.lam) ∈ r2.net.nodes := by decide +kernel
  have wire : r2.net.HasWire (.port 7 2) (.port 1 1) := by unfold Net.HasWire; decide +kernel
  have reg := FanNativeWires.Regular.of_wellFormed wf
  obtain ⟨written,tail⟩ := StableTail.of_binder_path (key := labelKey r2) (name := some originKey)
    reg pair owner (.direct wire)
  obtain rfl := StableTail.report_direct reg owner wire tail
  have recorded : NativeKeyedFanControl.Recorded r2 := by
    intro v tag holds
    exact NativeKeyedFanControl.compiled_recorded closed pretrace.steps holds
  have keep := NativeRetainedFanNames.retained_labelKeys fire2
  have fronts := NativeKeyedLappCopy.front_keys fire2 ⟨rfl,rfl⟩ recorded
  have oldArm : r2.net.HasWire (.port (8+b.toNat) 2) (.port 11 (b.toNat+1)) := by
    cases b <;> unfold Net.HasWire <;> decide +kernel
  have routed : FrozenCopyRead.routed r2.net 7 11 (.port (8+b.toNat) 2) =
      some (.port (8+b.toNat) 2) := by cases b <;> rfl
  obtain ⟨oldEnd,newEnd,oldCtx,newCtx,oldPath,newPath,oldHit,newHit,report,equal⟩ :=
    paired_heads (oldKey := labelKey r2) (key := labelKey r3) (j := true)
      wf pair keep fronts oldArm routed owner tail ctx env
  have observed : (oldCtx (some originKey)).head? = some b := by
    rw [report]
    change (FanContext.push (labelKey r2 11 .dupNeg) b ctx (some originKey)).head? = some b
    rw [actual_keys.1]
    simp [FanContext.push]
  exact ⟨oldEnd,newEnd,oldCtx,newCtx,oldPath,newPath,oldHit,newHit,observed,equal.trans observed⟩

end S8S10.PortOrigin.NativeKeyedLappBinderSeam.Regression
