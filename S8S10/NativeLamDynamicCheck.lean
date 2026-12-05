import S8S10.NativeLamDynamicFrames
import S8S10.NativeLamIdentityRead

/-! A finite check over the actual old reader tree. The frame stack records
each dynamic lambda visit. Branch agreement is tested only at a copied
binder leaf, not for every physical owner or every frame globally. -/
namespace S8S10.PortOrigin.NativeLamDynamicCheck

open NativeLamIdentityRead (Key)
open NativeLamFramePositions (Frames)
open NativeLamDynamicFrames (Choice)
open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open NativeReadCorridorTransfer (Cursor)

/-- Record the new owner selected at each actual old copied-lambda visit.
At a copied-binder leaf only, its current request bit must select the same
new owner as the copied frames. Successful old lookup already ensures that
only one such old-owner frame exists at any leaf to which this matters.
Retained variables require no additional condition. -/
def Check (r : RefState) (f : Frame) : Nat → Frames → Cursor Key → Prop
  | 0, _, _ => True
  | fuel+1, frames, (e,ctx) =>
    match rawMove r.net (labelKey r) e ctx with
    | (.binder owner,_) =>
        if owner = f.positiveId then
          match ctx (labelKey r f.negativeId .dupNeg) with
          | [] => False
          | b::_ => Choice f frames b
        else True
    | (.abstraction owner,next) =>
        if owner = f.positiveId then
          match next (labelKey r f.negativeId .dupNeg) with
          | [] => False
          | b::_ => Check r f fuel ((owner,f.before.nextId+b.toNat)::frames) (.port owner 2,next)
        else Check r f fuel ((owner,owner)::frames) (.port owner 2,next)
    | (.application fn arg,next) =>
        Check r f fuel frames (fn,next) ∧ Check r f fuel frames (arg,next)
    | (.follow out,next) => Check r f fuel frames (out,next)
    | (.stuck,_) => True

instance instDecidableCheck (r : RefState) (f : Frame) (fuel : Nat)
    (frames : Frames) (cursor : Cursor Key) : Decidable (Check r f fuel frames cursor) := by
  induction fuel generalizing frames cursor with
  | zero => exact isTrue trivial
  | succ fuel ih =>
    letI (frames : Frames) (cursor : Cursor Key) : Decidable (Check r f fuel frames cursor) := ih frames cursor
    unfold Check
    split
    · split
      · split <;> infer_instance
      · infer_instance
    · split
      · split <;> infer_instance
      · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance

end S8S10.PortOrigin.NativeLamDynamicCheck
