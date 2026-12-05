import S8S10.NativeKeyedInputFanHistory
import S8S10.NativeKeyedCopiedOperandRegression

namespace S8S10.PortOrigin.NativeKeyedBodyStackHistoryRegression
open NativeKeyedCopiedOperand.Regression
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBodyHeads (Descends)

/-- The already verified source/prefix, without another read-tree fixture. -/
theorem beta_prefix : Schedule.Trace (RefFire NativeAnnLastWitness.oracle) [f0] r0 r1 :=
  .cons fire0 .nil

theorem beta_only : ∀ f ∈ [f0], f.action = ⟨.lam,.app,none⟩ := by
  intro f h
  cases List.mem_singleton.mp h
  rfl

/-- A local compiler syntax certificate for the retained u u body. It
contains only old physical nodes/wires; it is not a keyed read result. -/
theorem body_syntax : Compiler.SyntaxAt r2.net [9] (.port 9 2)
    (.app (.var 0) (.var 0)) := by
  refine .app (id := 10) (by decide +kernel) (by unfold Net.HasWire; decide +kernel) ?_ ?_
  · exact .var (by decide) rfl (by decide +kernel)
      (.via (id := 11) (by unfold Net.HasWire; decide +kernel) (.inl rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))
  · exact .var (by decide) rfl (by decide +kernel)
      (.via (id := 11) (by unfold Net.HasWire; decide +kernel) (.inr rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))

/-- Key isolation is now derived from the real beta prefix and copy,
not checked separately for the two variable leaves. -/
theorem physical_barrier : NativeKeyedSyntaxStack.AppFronts r2.net
    (NativeRetainedFanNames.labelKey r2) (some originKey) :=
  NativeKeyedInputFanHistory.compiled_app_fronts (a := 8) closed beta_prefix beta_only fire1
    ⟨rfl,rfl⟩ actual_keys.1 (by decide +kernel) (by unfold Net.HasWire; decide +kernel)

/-- No edits at the argument's tested key along ANY actual finite body
path, including intermediate cursors and arbitrary incoming stack tails. -/
theorem all_body_paths
    (path : Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      env ctx (.port 9 2) finalEnv finalCtx target) :
    NativeKeyedStackEffects.PathEdits r2.net (NativeRetainedFanNames.labelKey r2)
      (some originKey) ctx (.port 9 2) finalCtx target [] :=
  NativeKeyedSyntaxStack.path_silent (.of_wellFormed wf2) physical_barrier
    (.inl ⟨_,_,body_syntax⟩) path

theorem operand_read (b : Bool) (fuel : Nat) :
    rawRead r2.net (NativeRetainedFanNames.labelKey r2) (fuel+2) [12+b.toNat,1]
      (branch b) (.port 8 1) = some (.var 0) :=
  NativeReadCorridorTransfer.mono (operand_at_actual_stack b) (by omega)

/-- The general history entry covers every descendant, rather than
manually composing the two actual leaf paths from the old regression. -/
theorem all_body_compatible (b : Bool) (fuel : Nat)
    (path : Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      env (branch b) (.port 9 2) finalEnv finalCtx target) :
    NativeKeyedBetaBody.Compatible (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      (fuel+2) (branch b) finalCtx (.port 8 1) :=
  NativeKeyedInputFanHistory.compiled_body_compatible (a := 8) closed beta_prefix beta_only fire1
    ⟨rfl,rfl⟩ actual_keys.1 (by decide +kernel) (by unfold Net.HasWire; decide +kernel)
    (by unfold Net.HasWire; decide +kernel) (by decide) body_syntax (operand_read b fuel) path

/-- The actual old nonempty operand read transfers at every body cursor.
Its empty-stack impossibility from the previous slice still applies. -/
theorem operand_everywhere (b : Bool) (fuel : Nat)
    (path : Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      env (branch b) (.port 9 2) finalEnv finalCtx target) :
    rawRead r2.net (NativeRetainedFanNames.labelKey r2) (fuel+2) [12+b.toNat,1]
      finalCtx (.port 8 1) = some (.var 0) :=
  NativeKeyedBetaBody.compatible_read (all_body_compatible b fuel path) (operand_read b fuel)

end S8S10.PortOrigin.NativeKeyedBodyStackHistoryRegression
