import S8S10.NativeKeyedLexicalFootprint
import S8S10.NativeBetaEnvironmentWitness
import S8S10.NativeAnnLastRetained

/-! Directed checks on two existing, genuinely compiled histories. No new
source-term search or post-beta semantic premise is introduced. -/
namespace S8S10.PortOrigin.NativeKeyedObservedKeys.History
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBetaBody (Compatible)

abbrev Key := Option LampingReadbackConstruction.ForkKey
def empty : FanContext.Context Key := fun _ => []
def sourceKey : LampingReadbackConstruction.ForkKey :=
  .input (.site [.body,.arg,.fn] (.fork []))

/-- Recover the existing x-binder's key from real retained producer data. -/
theorem lexical_key (b) :
    NativeRetainedFanNames.labelKey (NativeBetaEnvironmentRename.Witness.once b) 10 .dupNeg = some sourceKey := by
  cases b <;> decide +kernel

/-- The two actual lexical fan entrances push opposite bits before the
selected x leaf, so the use stack is not the original argument stack. -/
theorem actual_use_push (b bit : Bool) :
    rawMove (NativeBetaEnvironmentRename.Witness.once b).net
      (NativeRetainedFanNames.labelKey (NativeBetaEnvironmentRename.Witness.once b))
      (.port (if bit then 8 else 9) 1) empty =
      (.follow (.port 10 0),FanContext.push (some sourceKey) bit empty) := by
  cases b <;> cases bit <;> rfl

theorem use_stack_changed (bit : Bool) : FanContext.push (some sourceKey) bit empty ≠ empty := by
  intro equal
  have atKey := congrFun equal (some sourceKey)
  simp [FanContext.push,empty] at atKey

/-- After that real lexical hop, this cursor selects x at depth one.
This is an old selected-leaf read, not a proposed post-beta result. -/
theorem actual_selected_leaf (b bit : Bool) :
    rawRead (NativeBetaEnvironmentRename.Witness.once b).net
      (NativeRetainedFanNames.labelKey (NativeBetaEnvironmentRename.Witness.once b))
      1 [6,5,1] (FanContext.push (some sourceKey) bit empty) (.port 10 0) = some (.var 1) := by
  cases b <;> cases bit <;> rfl

/-- Automatic compatibility at the actual distinct use stacks. The only
read supplied is the already-proved ordinary old operand read, and the
new general footprint theorem handles every bit and both open arguments. -/
theorem actual_use_compatible (b bit : Bool) :
    Compatible (rawMove (NativeBetaEnvironmentRename.Witness.once b).net
      (NativeRetainedFanNames.labelKey (NativeBetaEnvironmentRename.Witness.once b)))
      4 empty (FanContext.push (some sourceKey) bit empty) (.port 4 1) :=
  compatible_of_ordinary (NativeBetaEnvironmentRename.Witness.operand_read b)

/-- This is an actual compiled prefix, followed by the real beta whose
selected leaf uses the preceding compatibility result. -/
theorem actual_use_reachable (b) :
    Schedule.Trace (RefFire NativeBetaEnvironmentRename.Witness.oracle)
      [NativeBetaEnvironmentRename.Witness.first b,NativeBetaEnvironmentRename.Witness.second b]
      (NativeBetaEnvironmentRename.Witness.initial b) (NativeBetaEnvironmentRename.Witness.twice b) :=
  (NativeBetaEnvironmentRename.Witness.two_betas b).1

/-- After the existing real LAM-copy, the whole root is ordinarily
unreadable but each pending beta operand still has a lexical variable read.
Thus local-footprint inference is strictly less demanding than an ordinary
readable-root premise. This is not an additional ANN experiment. -/
theorem copied_operand (right : Bool) :
    DemandTransparentRead.readAt NativeAnnLastWitness.s2.net 1 [3,2,1]
      (.port (if right then 9 else 8) 1) = some (.var (if right then 0 else 1)) := by
  cases right <;> decide +kernel

theorem copied_compatible (right : Bool) (leftStack rightStack : FanContext.Context Key) :
    Compatible (rawMove NativeAnnLastWitness.s2.net
      (NativeRetainedFanNames.labelKey NativeAnnLastWitness.s2))
      1 leftStack rightStack (.port (if right then 9 else 8) 1) :=
  compatible_of_ordinary (copied_operand right)

/-- Reachability, public producer names and the unreadable-root boundary
are inherited from the same existing fixed history, without a fixture key. -/
theorem copied_boundary :
    Schedule.Trace (RefFire NativeAnnLastWitness.oracle)
      [NativeAnnLastWitness.f0,NativeAnnLastWitness.f1] NativeAnnLastWitness.s0 NativeAnnLastWitness.s2 ∧
    NativeRetainedFanNames.labelKey NativeAnnLastWitness.s2 14 .dupPos = some NativeAnnLastRetained.originKey ∧
    NativeRetainedFanNames.labelKey NativeAnnLastWitness.s2 15 .dupNeg = some NativeAnnLastRetained.originKey ∧
    ∀ fuel env, DemandTransparentRead.readAt NativeAnnLastWitness.s2.net fuel env (.pin 0) = none :=
  ⟨.cons NativeAnnLastWitness.fire0 (.cons NativeAnnLastWitness.fire1 .nil),
    (NativeAnnLastRetained.keys .copied).1,(NativeAnnLastRetained.keys .copied).2,
    NativeAnnLastWitness.unreadable_root .copied⟩

end S8S10.PortOrigin.NativeKeyedObservedKeys.History
