import S8S10.NativeLamMarkerScope
import S8S10.NativeLamMarkerWitness

/-! The generic marked-path theorem instantiated at the actual pending
front=true LAM6 × DUP−13 in a closed compiled prefix. Both root branches
satisfy the leaf condition; no complete dynamic Check is supplied. -/
namespace S8S10.PortOrigin.NativeLamMarkerApplication

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness
open NativeBalancedFanRead (rawRead rawMove)
open NativeRetainedFanNames (labelKey)
open NativeLamDynamicFrames (Choice Valid)
open NativeLamFramePositions (Frames)
open NativeReadCorridorTransfer (Skip)
open FanContext (Context push)

def frames (b : Bool) : Frames :=
  [(18+b.toNat,18+b.toNat),(6,26+b.toNat),(10+b.toNat,10+b.toNat)]

/-- This is the actual frame stack: one retained lambda on each side of
the copied dynamic frame. Its new owner is selected at the real request. -/
theorem frames_valid (b : Bool) : Valid s5 f5 (frames b) := by
  apply Valid.cons (.kept (tag := .lam) ?_ ?_ ?_)
  · apply Valid.cons (.copied b)
    apply Valid.cons (.kept (tag := .lam) ?_ ?_ ?_) Valid.nil
    · cases b <;> decide +kernel
    · cases b <;> decide +kernel
    · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel

/-- Automatically derive the remaining leaf Check from a successful scoped
root path and branch-preserving actual fan geometry. It is an output here,
not an input; no computed terminal stack equation is used as a premise. -/
theorem leaf_from_root (b : Bool) (ctx : Context Key) :
    (binderPoint b ctx).cursor.2 (labelKey s5 f5.negativeId .dupNeg) =
      b :: ctx (some requestKey) ∧
    Choice f5 (frames b) b ∧
    NativeLamDynamicCheck.Check s5 f5 1 (frames b) (binderPoint b ctx).cursor ∧
    ∃ remaining, rawRead s5.net (labelKey s5) remaining
      (binderPoint b ctx).env (binderPoint b ctx).cursor.2 (binderPoint b ctx).cursor.1 =
        some (.var 1) := by
  obtain ⟨fuel,term,hit⟩ := body_readable b ctx
  exact NativeLamMarkerScope.restored_leaf
    (f := f5) (before := [(18+b.toNat,18+b.toNat)]) (after := [(10+b.toNat,10+b.toNat)])
    (body_events b ctx) rfl rfl hit (copied_binder _) (word_marked b)
    (by simp [bodyPoint,FanContext.push]; rfl)

/-- Actual post-installation layer comparison obtained from the generic
scope theorem, using this real firing, real keys and retained residents. -/
theorem installed_from_root (b : Bool) (ctx : Context Key) :
    ∃ final, Skip (rawMove s6.net (labelKey s6)) 1
      (.port 24 0,(binderPoint b ctx).cursor.2) final ∧
      NativeRelationalRead.Layer (rawMove s5.net (labelKey s5)) (rawMove s6.net (labelKey s6))
        (NativeLamDynamicRead.Related s5 f5)
        ⟨(frames b).map Prod.fst,(binderPoint b ctx).cursor⟩
        ⟨(frames b).map Prod.snd,final⟩ := by
  obtain ⟨fuel,term,hit⟩ := body_readable b ctx
  apply NativeLamMarkerScope.installed_leaf closed pre5 fire5 copy_action
    (f := f5) (before := [(18+b.toNat,18+b.toNat)]) (after := [(10+b.toNat,10+b.toNat)])
    (body_events b ctx) rfl rfl hit (copied_binder _) (word_marked b)
    (by simp [bodyPoint,FanContext.push]; rfl) (frames_valid b)
  · change s5.net.HasWire (.port 24 0) (.port 6 1)
    unfold Net.HasWire
    decide +kernel
  · rfl

/-- A direct public-reader check of the installed local query agrees with
the generic layer theorem for every incoming context and both branches. -/
theorem installed_local_read (b : Bool) (ctx : Context Key) :
    rawRead s6.net (labelKey s6) 2 ((frames b).map Prod.snd)
      (push (some requestKey) b ctx) (.port 24 0) = some (.var 1) := by
  cases b <;> rfl

end S8S10.PortOrigin.NativeLamMarkerApplication
