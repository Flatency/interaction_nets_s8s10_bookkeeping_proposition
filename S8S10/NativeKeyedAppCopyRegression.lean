import S8S10.NativeKeyedAppCopy
import S8S10.NativeAnnLastWitness

namespace S8S10.PortOrigin.NativeKeyedAppCopy.Regression
open NativeAnnLastWitness (oracle advance Blocked)
open NativeBalancedFanRead (rawRead)

/-- A directed source: the copied lambda calls its own binder, making its
positive binder fan meet APP. This is not a constant-key raw-reader toy. -/
def source : Term := .lam (.app (.lam (.app (.var 0) (.var 0)))
  (.lam (.app (.var 0) (.var 1))))
def afterBeta : Term := .lam (.app (.lam (.app (.var 0) (.var 1)))
  (.lam (.app (.var 0) (.var 1))))
def r0 := refInit (fun _ => true) source
def f0 := frameOf oracle r0 3 2 .lam .app
def r1 := advance r0 3 2 .lam .app
def f1 := frameOf oracle r1 6 5 .lam .dupNeg
def r2 := advance r1 6 5 .lam .dupNeg
def f2 := frameOf oracle r2 10 7 .dupPos .app
def r3 := advance r2 10 7 .dupPos .app

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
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
  .follow rfl (.abstraction rfl (.left rfl (.abstraction rfl (.follow rfl (.left rfl (.stuck rfl))))))
private theorem blocked_after : Blocked (DemandTransparentRead.view r3.net) (.pin 0) :=
  .follow rfl (.abstraction rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl)))))

theorem old_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt r2.net fuel env (.pin 0) = none :=
  blocked_before.transparent fuel env

theorem post_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt r3.net fuel env (.pin 0) = none :=
  blocked_after.transparent fuel env

/-- The new whole-root read is derived from the universal theorem. -/
theorem post_keyed : ∃ fuel, rawRead r3.net (NativeRetainedFanNames.labelKey r3)
    fuel [] (fun _ => []) (.pin 0) = some afterBeta :=
  (compiled_root_equiv closed pretrace.steps fire2 ⟨rfl,rfl⟩).mp ⟨60,old_keyed⟩

def originKey : LampingReadbackConstruction.ForkKey :=
  .input (.site [.body,.fn] (.fork []))
theorem actual_keys :
    NativeRetainedFanNames.labelKey r2 10 .dupPos = some originKey ∧
    NativeRetainedFanNames.labelKey r3 14 .dupNeg = some originKey ∧
    NativeRetainedFanNames.labelKey r3 15 .dupPos = some originKey := by
  have old : NativeRetainedFanNames.labelKey r2 10 .dupPos = some originKey := by decide +kernel
  have keys := front_keys fire2 ⟨rfl,rfl⟩ (NativeKeyedFanControl.compiled_recorded closed pretrace.steps)
  exact ⟨old,(keys false).trans old,(keys true).trans old⟩

theorem source_beta : Term.Beta source afterBeta := .body (.contract _ _)
theorem no_pairing : ∀ f ∈ [f0,f1,f2], f.action.pairing = none := by
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> rfl

end S8S10.PortOrigin.NativeKeyedAppCopy.Regression
