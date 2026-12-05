import S8S10.NativeLamRequestCut
import S8S10.NativeLamMarkerScope

/-! A copied-binder leaf uses the complete physical word after first-cut
splicing. The cut prefix need not restore the incoming request stack. -/
namespace S8S10.PortOrigin.NativeLamResidualLeaf

open NativeLamRequestCut (Cut)
open NativeLamIdentityRead (Key)
open NativeRelationalRead (Point read step)
open NativeLamFanTrace (Events)
open NativeLamFanWord (run)
open NativeLamFramePositions (Frames)
open NativeLamDynamicFrames (Choice Valid)
open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeReadCorridorTransfer (Skip)
open FanContext (push)

def oldBody (cut : Cut r f p owners initialWord last) : Point Key :=
  ⟨f.positiveId::cut.point.env,
    (.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩

/-- Old success supplies a unique selected lexical frame. The head at the
leaf is computed from the entire actual word, including the un-restored
first block and its actual suffix. Neither Marked nor a terminal context
head equation nor a complete Check is assumed. -/
theorem copied_leaf (cut : Cut r f p owners initialWord last)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    {before after : Frames}
    (suffixPath : Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      (oldBody cut) suffixOwners suffixWord z)
    (outer : cut.point.env = after.map Prod.fst)
    (entered : before.map Prod.fst = suffixOwners)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (wordHead : run ((cut.beforeWord ++ [.push cut.branch,.idle]) ++ suffixWord)
      (p.cursor.2 (labelKey r f.negativeId .dupNeg)) = some (cut.branch::tail)) :
    z.cursor.2 (labelKey r f.negativeId .dupNeg) = cut.branch::tail ∧
    Choice f (before ++ (f.positiveId,f.before.nextId+cut.branch.toNat)::after) cut.branch ∧
    NativeLamDynamicCheck.Check r f 1
      (before ++ (f.positiveId,f.before.nextId+cut.branch.toNat)::after) z.cursor ∧
    ∃ remaining, read (rawMove r.net (labelKey r)) remaining z = some (.var before.length) := by
  have prefixPath := (cut.splice closed pre fire act).1
  obtain ⟨remaining,body,bodyHit⟩ := prefixPath.forget.readable hit
  have total := prefixPath.trans suffixPath
  have effect := total.effect
  have top : z.cursor.2 (labelKey r f.negativeId .dupNeg) = cut.branch::tail :=
    Option.some.inj (effect.symm.trans wordHead)
  have initialEnv : (oldBody cut).env = f.positiveId :: after.map Prod.fst := by
    simp only [oldBody,outer]
  obtain ⟨choice,readable⟩ := NativeLamMarkerScope.scoped_choice
    suffixPath.forget initialEnv entered bodyHit terminal cut.branch
  refine ⟨top,choice,?_,readable⟩
  simpa only [NativeLamDynamicCheck.Check,terminal,ite_true,top] using choice

/-- The residual-word leaf certificate reaches the actual installed binder
front. Dynamic frame validity, the old binder wire and its route are the
remaining physical/scope interface; no new-side read is a premise. -/
theorem installed_copied_leaf (cut : Cut r f p owners initialWord last)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    {before after : Frames}
    (suffixPath : Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      (oldBody cut) suffixOwners suffixWord z)
    (outer : cut.point.env = after.map Prod.fst)
    (entered : before.map Prod.fst = suffixOwners)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (wordHead : run ((cut.beforeWord ++ [.push cut.branch,.idle]) ++ suffixWord)
      (p.cursor.2 (labelKey r f.negativeId .dupNeg)) = some (cut.branch::tail))
    (valid : Valid r f (before ++ (f.positiveId,f.before.nextId+cut.branch.toNat)::after))
    (wire : r.net.HasWire z.cursor.1 (.port f.positiveId 1))
    (transport : FanNativeWires.route .lam f.positiveId f.negativeId f.before.nextId
      z.cursor.1 = some e') :
    ∃ final, Skip (rawMove u.net (labelKey u)) 1 (e',z.cursor.2) final ∧
      NativeRelationalRead.Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u))
        (NativeLamDynamicRead.Related r f)
        ⟨(before ++ (f.positiveId,f.before.nextId+cut.branch.toNat)::after).map Prod.fst,z.cursor⟩
        ⟨(before ++ (f.positiveId,f.before.nextId+cut.branch.toNat)::after).map Prod.snd,final⟩ := by
  obtain ⟨top,choice,_,_⟩ := copied_leaf cut closed pre fire act
    suffixPath outer entered hit terminal wordHead
  exact NativeLamDynamicRead.binder_layer closed pre fire act valid cut.branch wire transport top choice

end S8S10.PortOrigin.NativeLamResidualLeaf
