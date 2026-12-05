import S8S10.NativeKeyedErasureTrace
import S8S10.NativeAnnLastWitness

/-! Directed compiled example: `λx. (λq. W) (λy. y x)`, where W is the
existing closed copied-window witness. An erased argument still shares its
outer lexical component via x; disconnection is not available. -/
namespace S8S10.PortOrigin.NativeKeyedErasure.Regression

open NativeAnnLastWitness (oracle advance afterFirstSource Blocked)
open NativeBalancedFanRead (rawRead)

def source : Term := .lam (.app (.lam NativeAnnLastWitness.source) (.lam (.app (.var 0) (.var 1))))
def s0 := refInit (fun _ => true) source
def f0 := frameOf oracle s0 3 2 .lam .app
def s1 := advance s0 3 2 .lam .app
def f1 := frameOf oracle s1 8 7 .lam .app
def s2 := advance s1 8 7 .lam .app
def f2 := frameOf oracle s2 14 13 .lam .dupNeg
def s3 := advance s2 14 13 .lam .dupNeg
def f3 := frameOf oracle s3 16 15 .lam .eraNeg
def s4 := advance s3 16 15 .lam .eraNeg

private theorem closed : source.Closed := by
  simp [source,NativeAnnLastWitness.source,Term.Closed,Term.Scoped]
private theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire2 : RefFire oracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire3 : RefFire oracle s3 f3 s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem reachable : Schedule.Trace (RefFire oracle) [f0,f1,f2,f3] s0 s4 :=
  .cons fire0 (.cons fire1 (.cons fire2 (.cons fire3 .nil)))

/-- Actual connectedness chain by owner adjacency, from pin 0 through NFRC
0, the outer lambda1 and APP17 to the erased lambda16. -/
theorem real_wires : s3.net.HasWire (.pin 0) (.port 0 1) ∧
    s3.net.HasWire (.port 0 0) (.port 1 0) ∧
    s3.net.HasWire (.port 1 1) (.port 17 1) ∧
    s3.net.HasWire (.port 17 2) (.port 16 2) := by unfold Net.HasWire; decide +kernel

theorem before_unreadable (fuel : Nat) :
    DemandTransparentRead.readAt s3.net fuel [] (.pin 0) = none := by
  apply Blocked.transparent
  exact .follow rfl (.abstraction rfl (.abstraction rfl (.abstraction rfl (.abstraction rfl
    (.left rfl (.right rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl))))))))))

theorem after_unreadable (fuel : Nat) :
    DemandTransparentRead.readAt s4.net fuel [] (.pin 0) = none := by
  apply Blocked.transparent
  exact .follow rfl (.abstraction rfl (.abstraction rfl (.abstraction rfl (.abstraction rfl
    (.left rfl (.right rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl))))))))))

private theorem old : rawRead s3.net (NativeRetainedFanNames.labelKey s3) 40 []
    (fun _ => []) (.pin 0) = some (.lam afterFirstSource) := by decide +kernel

theorem preserved : rawRead s4.net (NativeRetainedFanNames.labelKey s4) 40 []
    (fun _ => []) (.pin 0) = some (.lam afterFirstSource) :=
  fire_forward (fire2.wellFormed (fire1.wellFormed (fire0.wellFormed (compileRoot_wellFormed _ _ closed))))
    fire3 (.inr rfl) old

end S8S10.PortOrigin.NativeKeyedErasure.Regression
