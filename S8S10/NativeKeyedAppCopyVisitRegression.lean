import S8S10.NativeKeyedAppCopy
import S8S10.NativeKeyedAppCopyRegression

namespace S8S10.PortOrigin.NativeKeyedAppCopyVisitRegression
open NativeKeyedAppCopy (output result_visits result_empty_no_copy_visit)
open NativeKeyedSkeletonTransport (SocketVisit)
open NativeBalancedFanRead (rawRead)

-- A hand-wired local example. The APP argument and both fan arms are
-- separate identity lambdas. It is not asserted to be compiler-reachable.
private def net : Net Tag := ⟨[(0,.dupPos),(1,.app),(2,.lam),(3,.lam),(4,.lam)],
  [(.pin 0,.port 1 2),(.port 0 0,.port 1 0),(.port 0 1,.port 2 0),
   (.port 0 2,.port 3 0),(.port 1 1,.port 4 0),(.port 2 1,.port 2 2),
   (.port 3 1,.port 3 2),(.port 4 1,.port 4 2)]⟩
private def after := output net 0 1
private def key (_ : Nat) (_ : Tag) : Unit := ()
private def empty : FanContext.Context Unit := fun _ => []
private def headed (b : Bool) : FanContext.Context Unit := fun _ => [b]

private theorem wf : net.WellFormed nativeSignature [.neg] := by
  unfold Net.WellFormed
  decide +kernel
private theorem active : ActiveAt nativeSignature net 0 1 .dupPos .app := by
  unfold ActiveAt Net.HasWire
  decide +kernel
private theorem wire : net.HasWire (.pin 0) (.port 1 2) := by
  unfold Net.HasWire
  decide +kernel

/-- A real available argument read does not force the enclosing old
eager APP to have the bit now demanded by its new result front. -/
theorem empty_obstruction :
    SocketVisit net key (.pin 0,empty) [] [] (.port 1 2) empty ∧
    rawRead net key 4 [] empty (.port 1 1) = some (.lam (.var 0)) ∧
    (∀ (b : Bool) path frames out, ¬ SocketVisit after key (.pin 0,empty) path frames
      (.port (net.nextId+b.toNat) 2) out) := by
  refine ⟨.here active.2.2.1 rfl wire, rfl, ?_⟩
  intro b path frames out
  exact result_empty_no_copy_visit (oldKey := key) wf active rfl wire rfl rfl b

/-- Either supplied head bit makes the same finite eager result
observation on its actual fresh owner. -/
theorem selected_copy (b : Bool) :
    SocketVisit after key (.pin 0,headed b) [] [] (.port (net.nextId+b.toNat) 2)
      (NativeBalancedFanRead.setStack (headed b) () []) :=
  (result_visits (oldKey := key) wf active rfl wire rfl (show headed b () = b :: [] from rfl)).2

namespace Compiled
open NativeKeyedAppCopy.Regression (r2 r3 source closed pretrace fire2 originKey actual_keys)
open NativeBalancedFanRead (rawMove setStack)
open NativeRetainedFanNames (labelKey)
open FanContext (push)

private abbrev Key := Option LampingReadbackConstruction.ForkKey
private abbrev zero : FanContext.Context Key := fun _ => []
private abbrev branch (b : Bool) := push (some originKey) b zero
private abbrev address (b : Bool) : List Branch := [.body, if b then .arg else .fn,.body]
private abbrev frames (b : Bool) : List Nat := [1,if b then 9 else 8]

private theorem root_path (r : RefState) (b : Bool)
    (root : rawMove r.net (labelKey r) (.pin 0) zero = (.follow (.port 0 0),zero))
    (outer : rawMove r.net (labelKey r) (.port 0 0) zero = (.abstraction 1,zero))
    (app : rawMove r.net (labelKey r) (.port 1 2) zero = (.application (.port 4 0) (.port 4 1),zero))
    (copy : rawMove r.net (labelKey r) (.port 4 b.toNat) zero = (.abstraction (if b then 9 else 8),zero))
    (request : rawMove r.net (labelKey r) (.port (if b then 9 else 8) 2) zero =
      (.follow (.port 11 0),branch b))
    (atCopy : SocketVisit r.net (labelKey r) (.port 11 0,branch b) [] [] dest out) :
    SocketVisit r.net (labelKey r) (.pin 0,zero) (address b) (frames b) dest out := by
  cases b
  · exact .step root .follow (.step outer .body (.step app .fn
      (.step copy .body (.step request .follow atCopy))))
  · exact .step root .follow (.step outer .body (.step app .arg
      (.step copy .body (.step request .follow atCopy))))

/-- Two syntax addresses select the same physical APP before the copy,
then distinct APP owners. The guard is supplied by the actual copied
lambda body front, not by a whole-root successful-read premise. -/
theorem compiled_two_cuts (b : Bool) :
    SocketVisit r2.net (labelKey r2) (.pin 0,zero) (address b) (frames b)
      (.port 7 2) (branch b) ∧
    SocketVisit r3.net (labelKey r3) (.pin 0,zero) (address b) (frames b)
      (.port (12+b.toNat) 2) zero := by
  have wf := reference_compiled_wellFormed closed pretrace.steps
  have cut : ActiveAt nativeSignature r2.net 10 7 .dupPos .app := by
    unfold ActiveAt Net.HasWire
    decide +kernel
  have wire : r2.net.HasWire (.port 11 0) (.port 7 2) := by
    unfold Net.HasWire
    decide +kernel
  have pos : labelKey r3 (r2.net.nextId+3) .dupPos = labelKey r2 10 .dupPos :=
    actual_keys.2.2.trans actual_keys.1.symm
  have top : branch b (labelKey r2 10 .dupPos) = b :: [] := by
    rw [actual_keys.1]
    simp [branch,push]
  obtain ⟨old,new⟩ := result_visits wf cut pos wire (z := .port 11 0) rfl top
  have pop : setStack (branch b) (labelKey r2 10 .dupPos) [] = zero := by
    rw [actual_keys.1]
    funext k
    by_cases h : k = some originKey <;> simp [branch,setStack,push,h]
  rw [pop] at new
  exact ⟨root_path r2 b rfl rfl rfl (by cases b <;> rfl) (by cases b <;> rfl) old,
    root_path r3 b rfl rfl rfl (by cases b <;> rfl) (by cases b <;> rfl) new⟩

end Compiled

end S8S10.PortOrigin.NativeKeyedAppCopyVisitRegression
