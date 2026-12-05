import S8S10.NativeKeyedBetaBodyCheck
import S8S10.NativeBetaEnvironmentWitness

/-! Reuse the two existing compiler trajectories: an open variable and an
open lambda argument. Only old reads/support are computed; the post-read
comes from the general finite-body theorem. -/
namespace S8S10.PortOrigin.NativeKeyedBetaBody.Regression
open NativeBetaEnvironmentRename.Witness
open NativeBalancedFanRead (rawRead rawMove)

def empty : FanContext.Context (Option LampingReadbackConstruction.ForkKey) := fun _ => []

private theorem support (b) :
    Supported (once b).net (NativeRetainedFanNames.labelKey (once b)) 5 4 [1] 4 empty 7 [] empty (.port 5 2) := by
  cases b <;> decide +kernel

private theorem old_body (b) :
    rawRead (once b).net (NativeRetainedFanNames.labelKey (once b)) 7 [5,1] empty (.port 5 2) = some body := by
  cases b <;> decide +kernel

private theorem old_operand (b) :
    rawRead (once b).net (NativeRetainedFanNames.labelKey (once b)) 4 [1] empty (.port 4 1) = some (argument b) := by
  cases b <;> decide +kernel

/-- One general invocation handles every application, local binder,
selected shared leaf and ambient variable in each prior trajectory. -/
theorem substituted_body (b) :
    ∃ k, rawRead (twice b).net (NativeRetainedFanNames.labelKey (twice b)) k [1] empty (.port 1 2) =
      some (body.instantiate (argument b)) := by
  exact firing_body_instantiate
    ((first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b)))
    (second_fire b) rfl (old_operand b) (support b) (old_body b)
    (by cases b <;> decide +kernel)
    (by cases b <;> unfold Net.HasWire <;> decide +kernel)
    (by simp [Endpoint.away,second,frameOf])

/-- Only the unchanged outer lambda and demand wrapper are added; the
post-beta body tree is never assembled by hand or evaluated as a premise. -/
theorem root_read (b) :
    ∃ k, rawRead (twice b).net (NativeRetainedFanNames.labelKey (twice b)) k [] empty (.pin 0) = some (target b) := by
  obtain ⟨k,read⟩ := substituted_body b
  have outer : rawMove (twice b).net (NativeRetainedFanNames.labelKey (twice b)) (.port 0 0) empty =
      (.abstraction 1,empty) := by cases b <;> rfl
  have demand : rawMove (twice b).net (NativeRetainedFanNames.labelKey (twice b)) (.pin 0) empty =
      (.follow (.port 0 0),empty) := by cases b <;> rfl
  have eq : (body.instantiate (argument b)).lam = target b := by cases b <;> rfl
  exact ⟨k+2,by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,demand,outer,read,Option.map_some,eq]⟩

theorem compiled_correspondence (b) :
    Schedule.Trace (RefFire oracle) [first b,second b] (initial b) (twice b) ∧
    Schedule.Steps Term.Beta 2 (source b) (target b) ∧
    ∃ k, rawRead (twice b).net (NativeRetainedFanNames.labelKey (twice b)) k [] empty (.pin 0) = some (target b) :=
  ⟨(two_betas b).1,source_steps b,root_read b⟩

end S8S10.PortOrigin.NativeKeyedBetaBody.Regression
