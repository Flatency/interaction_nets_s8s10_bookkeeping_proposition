import S8S10.NativeKeyedPositiveFanControl
import S8S10.NativeAnnLastWitness

/-! The source and directed eager prefix are from MixedUnreadable.
We check this short prefix directly against RefFire, without importing
its heavy terminal/adequacy theorems. No such theorem is claimed here. -/
namespace S8S10.PortOrigin.NativeKeyedPositiveFanControl.Regression
open NativeAnnLastWitness (oracle advance Blocked)
open NativeBalancedFanRead (rawRead)

def source : Term := .lam (.app (.lam (.app (.var 0) (.var 0)))
  (.lam (.app (.var 1) (.var 0))))
def target : Term := .lam (.app (.var 0) (.lam (.app (.var 1) (.var 0))))
def r0 := refInit (fun _ => true) source
def f0 := frameOf oracle r0 1 0 .lam .nfrcNeg
def r1 := advance r0 1 0 .lam .nfrcNeg
def f1 := frameOf oracle r1 3 2 .lam .app
def r2 := advance r1 3 2 .lam .app
def f2 := frameOf oracle r2 6 5 .lam .dupNeg
def r3 := advance r2 6 5 .lam .dupNeg
def f3 := frameOf oracle r3 9 7 .nfrcPos .app
def r4 := advance r3 9 7 .nfrcPos .app
def f4 := frameOf oracle r4 11 4 .lam .app
def r5 := advance r4 11 4 .lam .app
def f5 := frameOf oracle r5 13 16 .dupPos .nfrcNeg
def r6 := advance r5 13 16 .dupPos .nfrcNeg

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
theorem fire0 : RefFire oracle r0 f0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle r1 f1 r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle r2 f2 r3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire3 : RefFire oracle r3 f3 r4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire4 : RefFire oracle r4 f4 r5 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire5 : RefFire oracle r5 f5 r6 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pretrace : Schedule.Trace (RefFire oracle) [f0,f1,f2,f3,f4] r0 r5 :=
  .cons fire0 (.cons fire1 (.cons fire2 (.cons fire3 (.cons fire4 .nil))))
theorem reachable : Schedule.Trace (RefFire oracle) [f0,f1,f2,f3,f4,f5] r0 r6 :=
  pretrace.append (.cons fire5 .nil)

theorem old_keyed : rawRead r5.net (NativeRetainedFanNames.labelKey r5)
    60 [] (fun _ => []) (.pin 0) = some target := by decide +kernel

theorem blocked : Blocked (DemandTransparentRead.view r5.net) (.pin 0) :=
  .abstraction rfl (.follow rfl (.follow rfl (.follow rfl
    (.right rfl (.follow rfl (.stuck rfl))))))

theorem old_unreadable (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt r5.net fuel env (.pin 0) = none :=
  blocked.transparent fuel env

theorem post_unreadable : ¬ DemandTransparentRead.ReadsRoot r6.net t := by
  intro hit
  have prior := (DemandSkeletonTransport.read_iff (.cons fire5 .nil)
    (reference_compiled_wellFormed closed pretrace.steps)
    (by intro f mem; cases List.mem_singleton.mp mem; rfl)).mpr hit
  obtain ⟨fuel,read⟩ := prior
  rw [old_unreadable] at read
  contradiction

/-- The prefix contains no fan/fan choice. It is still only a RefFire
client, not a new public source-report/Lineage admission theorem. -/
theorem no_pairing : ∀ f ∈ [f0,f1,f2,f3,f4,f5], f.action.pairing = none := by
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Derived using the general physical theorem, not evaluated as an
expected post-state read and not assumed as a certificate. -/
theorem post_keyed : ∃ fuel, rawRead r6.net (NativeRetainedFanNames.labelKey r6)
    fuel [] (fun _ => []) (.pin 0) = some target :=
  (compiled_dup (normal := true) closed pretrace.steps fire5 ⟨rfl,rfl⟩).mp ⟨60,old_keyed⟩

def originKey : LampingReadbackConstruction.ForkKey :=
  .input (.site [.body,.fn] (.fork []))
theorem actual_keys :
    NativeRetainedFanNames.labelKey r5 13 .dupPos = some originKey ∧
    NativeRetainedFanNames.labelKey r6 (r5.net.nextId+2) .dupPos = some originKey := by
  constructor
  · decide +kernel
  · have h := dup_key (normal := true) fire5 ⟨rfl,rfl⟩
      (NativeKeyedFanControl.compiled_recorded closed pretrace.steps)
    exact h.trans (by decide +kernel)

theorem source_reduces : source.Reduces target :=
  (Term.normalizeFor_sound (fuel := 2) (by decide +kernel : source.normalizeFor 2 = some target)).1

end S8S10.PortOrigin.NativeKeyedPositiveFanControl.Regression
