import S8S10.NativeKeyedIdentityTrace
import S8S10.NativeAnnLastWitness

/-! Put the existing closed ANN-last witness in the argument of an untouched
identity. Schedule only its two inner steps first, so the outer identity
fires while its argument is keyed-readable but ordinary-unreadable. -/
namespace S8S10.PortOrigin.NativeKeyedIdentity.Regression

open NativeAnnLastWitness (oracle advance afterFirstSource Blocked)
open NativeBalancedFanRead (rawRead)

def source : Term := .app (.lam (.var 0)) NativeAnnLastWitness.source
def s0 := refInit (fun _ => true) source
def f0 := frameOf oracle s0 7 6 .lam .app
def s1 := advance s0 7 6 .lam .app
def f1 := frameOf oracle s1 13 12 .lam .dupNeg
def s2 := advance s1 13 12 .lam .dupNeg
def f2 := frameOf oracle s2 2 1 .lam .app
def s3 := advance s2 2 1 .lam .app

private theorem closed : source.Closed := by
  simp [source,NativeAnnLastWitness.source,Term.Closed,Term.Scoped]

private theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire2 : RefFire oracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem reachable : Schedule.Trace (RefFire oracle) [f0,f1,f2] s0 s3 :=
  .cons fire0 (.cons fire1 (.cons fire2 .nil))

theorem before_unreadable (fuel : Nat) :
    DemandTransparentRead.readAt s2.net fuel [] (.pin 0) = none := by
  apply Blocked.transparent
  exact .follow rfl (.right rfl (.abstraction rfl (.abstraction rfl (.abstraction rfl
    (.left rfl (.right rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl))))))))))

theorem after_unreadable (fuel : Nat) :
    DemandTransparentRead.readAt s3.net fuel [] (.pin 0) = none := by
  apply Blocked.transparent
  exact .follow rfl (.abstraction rfl (.abstraction rfl (.abstraction rfl
    (.left rfl (.right rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl)))))))))

private theorem old : rawRead s2.net (NativeRetainedFanNames.labelKey s2) 41 []
    (fun _ => []) (.pin 0) = some (.app (.lam (.var 0)) afterFirstSource) := by
  decide +kernel

/-- The target read is derived by the generic direct rule, without a
BodyReady certificate even though ordinary reading fails in the middle. -/
theorem one_development : ∃ u,
    Schedule.Steps Term.Beta 1 (.app (.lam (.var 0)) afterFirstSource) u ∧
    rawRead s3.net (NativeRetainedFanNames.labelKey s3) 41 [] (fun _ => []) (.pin 0) = some u := by
  have wf := fire1.wellFormed (fire0.wellFormed (compileRoot_wellFormed _ _ closed))
  have body : s2.net.HasWire (.port f2.positiveId 1) (.port f2.positiveId 2) := by
    unfold Net.HasWire
    decide +kernel
  have hit := fire_develop wf fire2 rfl body (by trivial) old
  have cnt : count s2.net (NativeRetainedFanNames.labelKey s2) f2.negativeId 41
    (fun _ => []) (.pin 0) = 1 := by
    decide +kernel
  rwa [cnt] at hit

end S8S10.PortOrigin.NativeKeyedIdentity.Regression
