import S8S10.NativeLamObservedRead
import S8S10.NativeLamReadNoReentryCheck

/-! A finite old-tree interface for the one-way non-front LAM-copy result.
The check and successful reading use precisely the same remaining fuel. -/
namespace S8S10.PortOrigin.NativeLamObservedCheck

open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (record labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (ResidentEnv)
open NativeLamObservedRead (bodyPoint NoReentry)
open NativeLamReadNoReentryCheck (Avoid)
open FanContext (push)
open LampingReadbackConstruction (fork)

variable {b : Bool}

/-- Successful body reading makes the finite no-reentry check complete for
all actual old descendants; no alternative positive-fan successor occurs. -/
theorem body_no_reentry
    (hit : rawRead r.net (labelKey r) fuel (f.positiveId::env)
      (push (labelKey r f.negativeId .dupNeg) b ctx) (.port f.positiveId 2) = some term)
    (checked : Avoid (rawMove r.net (labelKey r)) f.positiveId fuel (bodyPoint r f b env ctx)) :
    NoReentry r f b env ctx := by
  intro owners z next path
  exact NativeLamReadNoReentryCheck.no_reentry hit checked path next

/-- The branch entrance consumes exactly two old reader layers before the
body. The check uses fuel-2, and cannot silently run out before a successful
body has been read. No successful target read is among the inputs. -/
theorem forward_checked (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (target : record r f.negativeId .dupNeg = some tree) (decoded : fork tree = some (q,false))
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId) (resident : ResidentEnv r.net env)
    (hit : rawRead r.net (labelKey r) fuel env ctx root = some term)
    (checked : Avoid (rawMove r.net (labelKey r)) f.positiveId (fuel-2) (bodyPoint r f b env ctx)) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel env ctx root = some term := by
  apply NativeLamObservedRead.forward_of_success closed pre edge act target decoded entry away resident ?_ hit
  have wf := reference_compiled_wellFormed closed pre
  have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) entry
  have label := (NativeLamIdentityPorts.old_labels edge act wf).2
  have slot : NativeAnnCorridor.slot b = b.toNat+1 := by cases b <;> rfl
  have enter : rawMove r.net (labelKey r) root ctx =
      (.follow (.port f.negativeId 0),push (labelKey r f.negativeId .dupNeg) b ctx) := by
    simpa only [rawMove,mate,label,Option.map_some,slot] using
      NativeAnnCorridor.enter (labelKey r f.negativeId .dupNeg) b f.negativeId ctx
  have oldLam := NativeLamRequestGeometry.request_principal edge act wf
    (push (labelKey r f.negativeId .dupNeg) b ctx)
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,enter] at hit
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeBalancedFanRead.decode.eq_2,oldLam] at hit
      obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
      exact body_no_reentry bodyHit checked

end S8S10.PortOrigin.NativeLamObservedCheck
