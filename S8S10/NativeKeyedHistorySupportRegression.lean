import S8S10.NativeKeyedHistorySupport
import S8S10.NativeBetaMultiplicityWitness

/-! Reuse the existing two compiled trajectories, followed by an arbitrary
allowed suffix. No local ordinary reads or support trees are computed. -/
namespace S8S10.PortOrigin.NativeKeyedHistorySupport.Regression
open NativeBetaReadableDevelopment.Witness
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)

/-- The old zero/two logical-beta histories feed the general theorem,
including subsequent interleaved beta/administrative steps and actual keys. -/
theorem after_existing_histories (b : Bool)
    (suffix : Schedule.Trace (RefFire oracle) fs (twice b) s)
    (allowed : ∀ f ∈ fs, Allowed f)
    (path : Descends (rawMove s.net (NativeRetainedFanNames.labelKey s))
      [] rootCtx (.pin 0) env ctx e) (fuel : Nat) :
    NativeKeyedBetaBody.Compatible (rawMove s.net (NativeRetainedFanNames.labelKey s))
      fuel left right e := by
  apply compiled_compatible (NativeRetainedFanNames.labelKey s) (closed b) ((run b).append suffix) _ path
  intro f mem
  rcases List.mem_append.mp mem with before | after
  · exact .inl ((structural_frames b f before).1)
  · exact allowed f after

/-- The same actual histories derive local empty observation footprints
without importing their computed intermediate or final readback facts. -/
theorem existing_unobserved (b : Bool)
    (path : Descends (rawMove (twice b).net (NativeRetainedFanNames.labelKey (twice b)))
      [] rootCtx (.pin 0) env ctx e) (fuel : Nat) (stack) :
    NativeKeyedObservedKeys.observed (twice b).net (NativeRetainedFanNames.labelKey (twice b))
      fuel stack e = [] :=
  compiled_unobserved (NativeRetainedFanNames.labelKey (twice b)) (closed b) (run b)
    (fun f mem => .inl (structural_frames b f mem).1) path fuel stack

end S8S10.PortOrigin.NativeKeyedHistorySupport.Regression
