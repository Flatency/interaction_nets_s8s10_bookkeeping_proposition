import S8S10.NativeKeyedLappCopy
import S8S10.NativeKeyedPositiveFanControlRegression

namespace S8S10.PortOrigin.NativeKeyedLappCopy.Regression
open NativeAnnLastWitness (oracle advance Blocked)
open NativeBalancedFanRead (rawRead)

/-- The existing source λh.(λx.x x)(λz.h z), with only the argument
lambda's body application frozen. -/
abbrev source := NativeKeyedPositiveFanControl.Regression.source
def placement : Placement := fun addr => addr != [.body,.arg,.body]
def afterBeta : Term := .lam (.app (.lam (.app (.var 1) (.var 0)))
  (.lam (.app (.var 1) (.var 0))))
def r0 := refInit placement source
def f0 := frameOf oracle r0 3 2 .lam .app
def r1 := advance r0 3 2 .lam .app
def f1 := frameOf oracle r1 6 5 .lam .dupNeg
def r2 := advance r1 6 5 .lam .dupNeg
def f2 := frameOf oracle r2 7 11 .lapp .dupNeg
def r3 := advance r2 7 11 .lapp .dupNeg

theorem closed : source.Closed := NativeKeyedPositiveFanControl.Regression.closed
theorem fire0 : RefFire oracle r0 f0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle r1 f1 r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle r2 f2 r3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pretrace : Schedule.Trace (RefFire oracle) [f0,f1] r0 r2 :=
  .cons fire0 (.cons fire1 .nil)
theorem reachable : Schedule.Trace (RefFire oracle) [f0,f1,f2] r0 r3 :=
  pretrace.append (.cons fire2 .nil)

theorem old_keyed : rawRead r2.net (NativeRetainedFanNames.labelKey r2)
    60 [] (fun _ => []) (.pin 0) = some afterBeta := by decide +kernel

private theorem blocked_before : Blocked (DemandTransparentRead.view r2.net) (.pin 0) :=
  .follow rfl (.abstraction rfl (.left rfl (.abstraction rfl (.follow rfl (.right rfl (.stuck rfl))))))
private theorem blocked_after : Blocked (DemandTransparentRead.view r3.net) (.pin 0) :=
  .follow rfl (.abstraction rfl (.left rfl (.abstraction rfl (.right rfl (.follow rfl (.stuck rfl))))))

theorem old_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt r2.net fuel env (.pin 0) = none :=
  blocked_before.transparent fuel env

theorem post_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt r3.net fuel env (.pin 0) = none :=
  blocked_after.transparent fuel env

/-- No fan/fan oracle decision occurs in this actual short prefix. -/
theorem no_pairing : ∀ f ∈ [f0,f1,f2], f.action.pairing = none := by
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> rfl

/-- The post read is derived at the same fuel. It is not evaluated or used
as a hypothesis, and the copied LAPP occurs twice in this root unfolding. -/
theorem post_keyed : rawRead r3.net (NativeRetainedFanNames.labelKey r3)
    60 [] (fun _ => []) (.pin 0) = some afterBeta := by
  rw [compiled_root_at_fuel closed pretrace.steps fire2 ⟨rfl,rfl⟩]
  exact old_keyed

def originKey : LampingReadbackConstruction.ForkKey :=
  .input (.site [.body,.fn] (.fork []))
theorem actual_keys :
    NativeRetainedFanNames.labelKey r2 11 .dupNeg = some originKey ∧
    NativeRetainedFanNames.labelKey r3 14 .dupNeg = some originKey ∧
    NativeRetainedFanNames.labelKey r3 15 .dupNeg = some originKey := by
  have old : NativeRetainedFanNames.labelKey r2 11 .dupNeg = some originKey := by decide +kernel
  have keys := front_keys fire2 ⟨rfl,rfl⟩ (NativeKeyedFanControl.compiled_recorded closed pretrace.steps)
  exact ⟨old,(keys false).trans old,(keys true).trans old⟩

theorem source_beta : Term.Beta source afterBeta := .body (.contract _ _)

end S8S10.PortOrigin.NativeKeyedLappCopy.Regression
