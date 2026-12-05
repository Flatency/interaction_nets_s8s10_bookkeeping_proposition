import S8S10.NativeLamFanTrace
import S8S10.NativeLamDynamicLeaf

/-! A selected successful old lexical path supplies uniqueness of its copied
binder frame. A physical event grammar, checked on that path, supplies its
request bit. Neither the complete dynamic Check nor a new read is a premise. -/
namespace S8S10.PortOrigin.NativeLamMarkerScope

open NativeRelationalRead (Point step read)
open NativeReadCorridorTransfer (Move Skip)
open NativeLamReadTrace (Trace)
open NativeLamFramePositions (Frames)
open NativeLamDynamicFrames (Choice Valid)
open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open FanNativeWires (route)

/-- Only the old components of the surrounding dynamic frames are fixed.
Their new owners need not be a function of old physical owners. -/
theorem scoped_choice [DecidableEq K] {m : Move K} {p z : Point K} {before after : Frames}
    (path : Trace m p owners z)
    (initial : p.env = f.positiveId :: after.map Prod.fst)
    (entered : before.map Prod.fst = owners)
    (hit : read m fuel p = some term)
    (terminal : step m z = (.binder f.positiveId,next)) (b : Bool) :
    Choice f (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) b ∧
    ∃ remaining, read m remaining z = some (.var before.length) := by
  obtain ⟨remaining,body,seen⟩ := path.readable hit
  have environment : z.env = before.map Prod.fst ++ f.positiveId :: after.map Prod.fst := by
    rw [path.environment,initial,entered]
  have leaf := seen
  change NativeBalancedFanRead.decode m remaining z.env z.cursor.2 z.cursor.1 = some body at leaf
  rw [environment] at leaf
  obtain ⟨beforeAway,afterAway,value⟩ := NativeLamPathEnvironment.actual_binder_success terminal leaf
  refine ⟨(NativeLamDynamicFrames.choice_unique_frame before after beforeAway afterAway).mpr rfl,
    remaining,?_⟩
  simpa only [List.length_map] using seen.trans (congrArg some value)

/-- Distinct dynamic branch choices cannot both name the one frame selected
by successful old reading. This says nothing about reachability of a bad bit. -/
theorem scoped_choice_iff [DecidableEq K] {m : Move K} {p z : Point K} {before after : Frames}
    (path : Trace m p owners z)
    (initial : p.env = f.positiveId :: after.map Prod.fst)
    (entered : before.map Prod.fst = owners)
    (hit : read m fuel p = some term)
    (terminal : step m z = (.binder f.positiveId,next)) (b d : Bool) :
    Choice f (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) d ↔ d = b := by
  constructor
  · intro choice
    have eq := choice (f.positiveId,f.before.nextId+b.toNat) (by simp) rfl
    cases b <;> cases d <;> simp_all
  · intro same
    subst d
    exact (scoped_choice path initial entered hit terminal b).1


/-- A marker grammar on the physically extracted word preserves the selected
head and its entire older tail. Intermediate consumption is allowed. -/
theorem restored_top [DecidableEq K] {key : Nat → Tag → K}
    (path : NativeLamFanTrace.Events g key q p owners word z)
    (marked : NativeLamFanWord.Marked b word)
    (initial : p.cursor.2 q = b::tail) : z.cursor.2 q = b::tail := by
  have effect := path.effect
  rw [initial,marked.run tail] at effect
  exact (Option.some.inj effect).symm

/-- A successful scoped old path and its physical marker grammar discharge
the copied-binder leaf condition. No Choice, Check, position equality or
new-side reading is assumed. The path is only the selected old descendant. -/
theorem restored_leaf {p z : Point NativeLamIdentityRead.Key} {before after : Frames}
    (path : NativeLamFanTrace.Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p owners word z)
    (initialEnv : p.env = f.positiveId :: after.map Prod.fst)
    (entered : before.map Prod.fst = owners)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (marked : NativeLamFanWord.Marked b word)
    (initialTop : p.cursor.2 (labelKey r f.negativeId .dupNeg) = b::tail) :
    z.cursor.2 (labelKey r f.negativeId .dupNeg) = b::tail ∧
    Choice f (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) b ∧
    NativeLamDynamicCheck.Check r f 1
      (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) z.cursor ∧
    ∃ remaining, read (rawMove r.net (labelKey r)) remaining z = some (.var before.length) := by
  have top := restored_top path marked initialTop
  obtain ⟨choice,readable⟩ := scoped_choice path.forget initialEnv entered hit terminal b
  refine ⟨top,choice,?_,readable⟩
  simpa only [NativeLamDynamicCheck.Check,terminal,ite_true,top] using choice

/-- The same conditions connect directly to the real installed binder front.
The target layer is constructed by the actual LAM installer theorem; it is
not assumed to read successfully. Surrounding dynamic frames may differ. -/
theorem installed_leaf (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    {p z : Point NativeLamIdentityRead.Key} {before after : Frames}
    (path : NativeLamFanTrace.Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p owners word z)
    (initialEnv : p.env = f.positiveId :: after.map Prod.fst)
    (entered : before.map Prod.fst = owners)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (marked : NativeLamFanWord.Marked b word)
    (initialTop : p.cursor.2 (labelKey r f.negativeId .dupNeg) = b::tail)
    (valid : Valid r f (before ++ (f.positiveId,f.before.nextId+b.toNat)::after))
    (wire : r.net.HasWire z.cursor.1 (.port f.positiveId 1))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId z.cursor.1 = some e') :
    ∃ final, Skip (rawMove u.net (labelKey u)) 1 (e',z.cursor.2) final ∧
      NativeRelationalRead.Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u))
        (NativeLamDynamicRead.Related r f)
        ⟨(before ++ (f.positiveId,f.before.nextId+b.toNat)::after).map Prod.fst,z.cursor⟩
        ⟨(before ++ (f.positiveId,f.before.nextId+b.toNat)::after).map Prod.snd,final⟩ := by
  obtain ⟨top,choice,_,_⟩ := restored_leaf path initialEnv entered hit terminal marked initialTop
  exact NativeLamDynamicRead.binder_layer closed pre edge act valid b wire transport top choice

/-- If a first displayed restoration chooses the opposite physical branch,
then at this very copied-binder endpoint its leaf check fails. This is a
local obstruction conditional on an actual path, not a root counterexample;
a later segment could restore the bit before a different terminal endpoint. -/
theorem wrong_restoration_at_leaf {p z : Point NativeLamIdentityRead.Key} {before after : Frames}
    (path : NativeLamFanTrace.Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      p owners (prior ++ .pop :: (middle ++ [.push (!b)])) z)
    (initialEnv : p.env = f.positiveId :: after.map Prod.fst)
    (entered : before.map Prod.fst = owners)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (prefixMarked : NativeLamFanWord.Marked b prior)
    (inner : NativeLamFanWord.Balanced middle)
    (initialTop : p.cursor.2 (labelKey r f.negativeId .dupNeg) = b::tail) :
    z.cursor.2 (labelKey r f.negativeId .dupNeg) = (!b)::tail ∧
    ¬ NativeLamDynamicCheck.Check r f 1
      (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) z.cursor := by
  have effect := path.effect
  rw [initialTop,(NativeLamFanWord.first_wrong_restore prefixMarked inner tail).1] at effect
  have top := (Option.some.inj effect).symm
  refine ⟨top,?_⟩
  intro checked
  have choice : Choice f (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) (!b) := by
    simpa only [NativeLamDynamicCheck.Check,terminal,ite_true,top] using checked
  have bad := (scoped_choice_iff path.forget initialEnv entered hit terminal b (!b)).mp choice
  cases b <;> contradiction

end S8S10.PortOrigin.NativeLamMarkerScope
