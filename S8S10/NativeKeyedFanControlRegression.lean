import S8S10.NativeKeyedFanControl
import S8S10.NativeAnnLastRetained

namespace S8S10.PortOrigin.NativeKeyedFanControl.Regression
open NativeAnnLastWitness (oracle advance Blocked)
open NativeBalancedFanRead (rawRead)

def source : Term := .lam (.lam (.lam (.app
  (.lam (.app (.app (.var 3) (.app (.var 0) (.var 2)))
    (.app (.var 3) (.app (.var 0) (.var 1))))) (.lam (.var 0)))))
def afterBeta : Term := .lam (.lam (.lam (.app
  (.app (.var 2) (.app (.lam (.var 0)) (.var 1)))
  (.app (.var 2) (.app (.lam (.var 0)) (.var 0))))))
def r0 := refInit (fun _ => true) source
def f0 := frameOf oracle r0 5 4 .lam .app
def r1 := advance r0 5 4 .lam .app
def f1 := frameOf oracle r1 12 11 .lam .dupNeg
def r2 := advance r1 12 11 .lam .dupNeg
def f2 := frameOf oracle r2 1 0 .lam .nfrcNeg
def r3 := advance r2 1 0 .lam .nfrcNeg
def f3 := frameOf oracle r3 19 13 .nfrcPos .dupNeg
def r4 := advance r3 19 13 .nfrcPos .dupNeg

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
theorem fire0 : RefFire oracle r0 f0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle r1 f1 r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle r2 f2 r3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire3 : RefFire oracle r3 f3 r4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pretrace : Schedule.Trace (RefFire oracle) [f0,f1,f2] r0 r3 :=
  .cons fire0 (.cons fire1 (.cons fire2 .nil))
theorem reachable : Schedule.Trace (RefFire oracle) [f0,f1,f2,f3] r0 r4 :=
  pretrace.append (.cons fire3 .nil)

theorem old_keyed : rawRead r3.net (NativeRetainedFanNames.labelKey r3)
    60 [] (fun _ => []) (.pin 0) = some afterBeta := by decide +kernel

theorem blocked : Blocked (DemandTransparentRead.view r3.net) (.pin 0) :=
  .abstraction rfl (.follow rfl (.abstraction rfl (.abstraction rfl
    (.left rfl (.right rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl)))))))))

theorem old_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt r3.net fuel env (.pin 0) = none :=
  blocked.transparent fuel env

/-- Ordinary failure also persists, independently of the keyed proof. -/
theorem post_unreadable : ¬ DemandTransparentRead.ReadsRoot r4.net t := by
  intro hit
  have prior := (DemandSkeletonTransport.read_iff (.cons fire3 .nil)
    (reference_compiled_wellFormed closed pretrace.steps)
    (by intro f mem; cases List.mem_singleton.mp mem; rfl)).mpr hit
  obtain ⟨fuel,read⟩ := prior
  rw [old_unreadable] at read
  contradiction

/-- Only the old read is evaluated. The actual newborn fan and stack
behavior on the post-state are handled by the universal theorem. -/
theorem post_keyed : ∃ fuel, rawRead r4.net (NativeRetainedFanNames.labelKey r4)
    fuel [] (fun _ => []) (.pin 0) = some afterBeta :=
  (compiled_nfrc_dup closed pretrace.steps fire3 ⟨rfl,rfl⟩).mp ⟨60,old_keyed⟩

def originKey : LampingReadbackConstruction.ForkKey := .input (.site [] (.fork []))
theorem actual_keys :
    NativeRetainedFanNames.labelKey r3 13 .dupNeg = some originKey ∧
    NativeRetainedFanNames.labelKey r4 23 .dupNeg = some originKey := by
  constructor
  · decide +kernel
  · have h := nfrc_dup_key fire3 ⟨rfl,rfl⟩ (compiled_recorded closed pretrace.steps)
    exact h.trans (by decide +kernel)

theorem source_beta : Term.Beta source afterBeta := by
  exact .body (.body (.body (.contract _ _)))

end S8S10.PortOrigin.NativeKeyedFanControl.Regression
