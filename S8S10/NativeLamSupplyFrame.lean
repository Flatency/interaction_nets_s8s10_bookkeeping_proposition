import S8S10.NativeLamBodyScope
import S8S10.NativeLamRootPushOrigin
import S8S10.NativeLamCopyLocalRead
import S8S10.NativeLamFanStack
import S8S10.NativeLamReadTraceCompose

/-! The same actual LAM producer links a surviving body-front push to its
own copied lexical frame and binder lookup. The observed graph is the
current reachable post-birth graph; this is not pre/post read transport. -/
namespace S8S10.PortOrigin.NativeLamSupplyFrame

open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (Key)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove rawRead positions setStack)
open NativeLamReadTrace (Trace)
open NativeLamFanTrace (Events)
open NativeLamFanWord (run Balanced)
open NativeLamFanEvents (applyEvent)
open FanContext (push)

/-- Real body-port pairing supplies the newest actual frame. A surviving
push certificate then locates it under exactly the suffix's lambda owners.
The suffix may inspect arbitrary fans; its Balanced property can come from
NativeLamRootPushOrigin.pop_has_origin rather than a supplied head equation. -/
theorem located (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (b : Bool)
    (prefixPath : Trace (rawMove u.net (labelKey u))
      ⟨env,(.pin root,ctx)⟩ prior atPush)
    (supply : Readback.mate u.net atPush.cursor.1 =
      some (.port (f.before.nextId+3) (b.toNat+1)))
    (suffix : Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      atPush owners (.push b :: word) z) (survives : Balanced word) :
    ∃ older,
      atPush.env = (f.before.nextId+b.toNat) :: older ∧
      z.env = owners ++ (f.before.nextId+b.toNat) :: older ∧
      z.cursor.2 (labelKey r f.negativeId .dupNeg) =
        b :: atPush.cursor.2 (labelKey r f.negativeId .dupNeg) := by
  obtain ⟨older,frame⟩ := NativeLamBodyScope.root_supply_frame_of_steps
    closed pre edge act b prefixPath supply
  have environment := suffix.forget.environment
  rw [frame] at environment
  have effect := suffix.effect
  simp only [run,applyEvent,Option.bind_some,survives.run] at effect
  exact ⟨older,frame,environment,(Option.some.inj effect).symm⟩

/-- A successful current-graph lookup through this producer's binder front
selects exactly that entered frame. Its de Bruijn index is the number of
lambda entries after the supply, derived from old lookup success. Re-entry
and duplicate older occurrences are excluded by success, not assumed. -/
theorem paired_lookup_of_success (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (b : Bool)
    (prefixPath : Trace (rawMove u.net (labelKey u))
      ⟨env,(.pin root,ctx)⟩ prior atPush)
    (supply : Readback.mate u.net atPush.cursor.1 =
      some (.port (f.before.nextId+3) (b.toNat+1)))
    (suffix : Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      atPush owners (.push b :: word) z) (survives : Balanced word)
    (query : Readback.mate u.net z.cursor.1 = some (.port (f.before.nextId+2) 0))
    (hit : rawRead u.net (labelKey u) fuel z.env z.cursor.2 z.cursor.1 = some term) :
    ∃ older,
      atPush.env = (f.before.nextId+b.toNat) :: older ∧
      z.env = owners ++ (f.before.nextId+b.toNat) :: older ∧
      f.before.nextId+b.toNat ∉ owners ∧ f.before.nextId+b.toNat ∉ older ∧
      positions z.env (f.before.nextId+b.toNat) = [owners.length] ∧
      term = .var owners.length := by
  obtain ⟨older,frame,environment,top⟩ := located closed pre edge act b prefixPath supply suffix survives
  let tailCtx := setStack z.cursor.2 (labelKey r f.negativeId .dupNeg)
    (atPush.cursor.2 (labelKey r f.negativeId .dupNeg))
  have restore : push (labelKey r f.negativeId .dupNeg) b tailCtx = z.cursor.2 :=
    NativeLamFanStack.push_setStack_of_cons top
  have pop := NativeLamCopyLocalRead.binder_exit closed pre edge act query b tailCtx
  rw [restore] at pop
  have binder := NativeLamCopyLocalRead.selected_binder closed pre edge act b tailCtx
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    have childHit : rawRead u.net (labelKey u) fuel z.env tailCtx
        (.port (f.before.nextId+2) (b.toNat+1)) = some term := by
      simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,pop] using hit
    rw [environment] at childHit
    obtain ⟨newer,olderAway,value⟩ := NativeLamPathEnvironment.actual_binder_success binder childHit
    refine ⟨older,frame,environment,newer,olderAway,?_,value⟩
    rw [environment]
    exact NativeLamChainEnvironment.prefix_positions newer olderAway

/-- Complete successful current-root reading supplies the local successful
lookup automatically. The result identifies the exact dynamic frame and
query value; no target read in another graph is a hypothesis. -/
theorem paired_lookup_from_root (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) (b : Bool)
    (prefixPath : Trace (rawMove u.net (labelKey u))
      ⟨env,(.pin root,ctx)⟩ prior atPush)
    (supply : Readback.mate u.net atPush.cursor.1 =
      some (.port (f.before.nextId+3) (b.toNat+1)))
    (suffix : Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      atPush owners (.push b :: word) z) (survives : Balanced word)
    (query : Readback.mate u.net z.cursor.1 = some (.port (f.before.nextId+2) 0))
    (hit : rawRead u.net (labelKey u) fuel env ctx (.pin root) = some whole) :
    ∃ older remaining,
      atPush.env = (f.before.nextId+b.toNat) :: older ∧
      z.env = owners ++ (f.before.nextId+b.toNat) :: older ∧
      positions z.env (f.before.nextId+b.toNat) = [owners.length] ∧
      rawRead u.net (labelKey u) remaining z.env z.cursor.2 z.cursor.1 =
        some (.var owners.length) := by
  obtain ⟨remaining,term,read⟩ := (prefixPath.trans suffix.forget).readable hit
  obtain ⟨older,frame,environment,_,_,position,value⟩ :=
    paired_lookup_of_success closed pre edge act b prefixPath supply suffix survives query read
  exact ⟨older,remaining,frame,environment,position,by simpa only [value] using read⟩

end S8S10.PortOrigin.NativeLamSupplyFrame
