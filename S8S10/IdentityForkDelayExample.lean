import S8S10.IdentityForkRecognition
import S8S10.IdentityForkSourceTable
import S8S10.IdentityForkRun

namespace S8S10.PortOrigin.IdentityForkDelayExample

open Source (Addr)
open Compiler.CompiledForks (Origin rootLookup)
open IdentityForkRun (placement)
open IdentityForkSourceTable (defaultTable table refs)

/-- Both branches of this eager application contain a separate three-use beta. -/
def source : Term := .app IdentityForkRun.source IdentityForkRun.source
theorem closed : source.Closed := ⟨IdentityForkRun.closed,IdentityForkRun.closed⟩

def initial := refInit placement source
private def leftBeta : Trace.Move := ⟨3,2,.lam,.app⟩
private def leftCopy : Trace.Move := ⟨8,6,.lam,.dupNeg⟩
private def rightBeta : Trace.Move := ⟨10,9,.lam,.app⟩
private def rightCopy : Trace.Move := ⟨15,13,.lam,.dupNeg⟩

def birth := Trace.runScript initial [leftBeta,leftCopy]
def beforeRightCopy := rightBeta.fire birth
def both := rightCopy.fire beforeRightCopy

private def frame (r : RefState) (m : Trace.Move) : Frame := ⟨r.net,m.i,m.j,actionOf m.a m.b false⟩
def annFrame := frameOf (FixedReference.oracle true) both 22 23 .dupPos .dupNeg
def delayed : RefState :=
  ⟨contract nativeSignature both.net 22 23 .dupPos .dupNeg ((nativeRhs true .dupPos .dupNeg).getD default),
   annFrame :: both.past⟩

def leftOrigin : Origin := (rootLookup placement source 6).get (by rfl)
def rightOrigin : Origin := (rootLookup placement source 13).get (by rfl)
theorem left_fork : rootLookup placement source 6 = some leftOrigin := rfl
theorem right_fork : rootLookup placement source 13 = some rightOrigin := rfl

private instance (g : Net Tag) (i j : Nat) (a b : Tag) : Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

theorem birth_reached (o : Oracle) : Schedule.Steps (RefStep o) 2 initial birth :=
  Trace.script_reachable o initial [leftBeta,leftCopy] (by decide +kernel)

theorem both_reached (o : Oracle) : Schedule.Steps (RefStep o) 4 initial both :=
  Trace.script_reachable o initial [leftBeta,leftCopy,rightBeta,rightCopy] (by decide +kernel)

private def rightFrames := [frame birth rightBeta,frame beforeRightCopy rightCopy,annFrame]

/-- A scheduler can leave the left meeting pending while it processes the right
    beta, creates the right meeting, and fires its source-selected ANN. -/
theorem delay (o : Oracle) (selects : o both 22 23 = true) :
    Schedule.Trace (RefFire o) rightFrames birth delayed := by
  have beta : ActiveAt nativeSignature birth.net 10 9 .lam .app := by decide +kernel
  have copy : ActiveAt nativeSignature beforeRightCopy.net 15 13 .lam .dupNeg := by decide +kernel
  have pair : ActiveAt nativeSignature both.net 22 23 .dupPos .dupNeg := by decide +kernel
  refine .cons (.fire (rhs := (nativeRhs false .lam .app).getD default) beta ?_)
    (.cons (.fire (rhs := (nativeRhs false .lam .dupNeg).getD default) copy ?_) (.cons ?_ .nil))
  · cases o birth 10 9 <;> rfl
  · cases o beforeRightCopy 15 13 <;> rfl
  · have patch : nativeRhs (o both 22 23) .dupPos .dupNeg =
        some ((nativeRhs true .dupPos .dupNeg).getD default) := by rw [selects]; rfl
    have fire := RefFire.fire pair patch
    simpa only [frameOf,selects,FixedReference.oracle,annFrame,delayed] using fire

theorem right_ann :
    BindingChoice.select (defaultTable both [.arg] rightOrigin) = some true :=
  IdentityForkSourceTable.default_select closed (both_reached (FixedReference.oracle true))
    right_fork rfl rfl

theorem left_birth : IdentityForkRecognition.locate birth 18 19 = some ([.fn],leftOrigin) := by rfl
theorem right_birth : IdentityForkRecognition.locate both 22 23 = some ([.arg],rightOrigin) := by rfl

private theorem away : ∀ f ∈ rightFrames, DisjointPair f.positiveId f.negativeId 18 19 := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  obtain rfl := List.mem_singleton.mp mem
  decide

theorem delayed_reached : Schedule.Steps (RefStep (FixedReference.oracle true)) 5 initial delayed := by
  obtain ⟨fs,trace,length⟩ := (birth_reached (FixedReference.oracle true)).labels
  have path := (trace.append (delay _ rfl)).steps
  simpa [length,rightFrames] using path

theorem delayed_recognized : IdentityForkRecognition.locate delayed 18 19 = some ([.fn],leftOrigin) :=
  (IdentityForkRecognition.waits closed (birth_reached (FixedReference.oracle true)) (delay _ rfl)
    (by decide +kernel) away).trans left_birth

theorem delayed_active : ActiveAt nativeSignature delayed.net 18 19 .dupPos .dupNeg := by decide +kernel

/-- The extra source beta is at the right sibling, so read the left copies from
    event one. All four wire lists match their event-zero values at birth. -/
theorem same_wires :
    table delayed [.fn] leftOrigin [[.arg],[.fn]] (refs [.fn] leftOrigin 1) =
      defaultTable birth [.fn] leftOrigin := by
  apply IdentityForkSourceTable.disjoint_eq_default (moves := [[.arg]]) closed delayed_reached
    (birth_reached (FixedReference.oracle true)) left_fork rfl rfl
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    unfold SourceDisjointHistory.Apart
    decide
  · rfl

end S8S10.PortOrigin.IdentityForkDelayExample
