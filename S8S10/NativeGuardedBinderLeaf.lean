import S8S10.GuardedStackHead
import S8S10.NativeGuardedFanTrace
import S8S10.NativeLamMarkerScope

namespace S8S10.PortOrigin.NativeGuardedBinderLeaf

open GuardedStack (Op Runs Denotes summarize restrict ForcesHead)
open NativeGuardedFanTrace (forget)
open NativeLamFanWord (run)
open NativeLamFanEvents (applyEvent)
open NativeRelationalRead (Point step read)
open NativeLamFanTrace (Events)
open NativeLamFramePositions (Frames)
open NativeLamDynamicFrames (Choice Valid)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
open NativeReadCorridorTransfer (Skip)
open NativeLamCopyPorts (lambdaCopy)
open FanNativeWires (route)

theorem forget_run (guarded : Runs ops s t) : run (ops.map forget) s = some t := by
  induction guarded with
  | nil => rfl
  | idle _ ih => exact ih
  | push _ ih => exact ih
  | pop _ ih => exact ih

/-- The admitted fixed word agrees with the actual extracted effect.
Only its domains and output head are used; deeper entries may change. -/
theorem head_at_exit [DecidableEq K] {key : Nat → Tag → K}
    (path : Events g key q p owners word z)
    (erases : ops.map forget = word)
    (admitted : ∃ out, Denotes (summarize ops) (p.cursor.2 q) out)
    (entry : ∃ tail, p.cursor.2 q = entryBits ++ tail)
    (head : ForcesHead (restrict entryBits (summarize ops)) b) :
    ∃ tail, z.cursor.2 q = b :: tail := by
  obtain ⟨out,accepted⟩ := admitted
  have actual := forget_run ((GuardedStack.summarize_spec _ _ _).mp accepted)
  rw [erases] at actual
  have readOut := Option.some.inj (path.effect.symm.trans actual)
  have h := (GuardedStack.forcesHead_spec _ _).mp head _ _
    ((GuardedStack.restrict_spec _ _ _ _).mpr ⟨entry,accepted⟩)
  rw [← readOut] at h
  generalize t : z.cursor.2 q = stack at h
  cases stack with
  | nil => cases h
  | cons bit tail =>
    have eq : bit = b := Option.some.inj h
    exact ⟨tail,by rw [eq]⟩

/-- Check at the actual selected copied-binder leaf. The lexical part
comes from the successful old tree; the guard supplies only the head. -/
theorem leaf_check {p z : Point NativeLamIdentityRead.Key} {before after : Frames}
    (path : Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg) p owners word z)
    (initialEnv : p.env = f.positiveId :: after.map Prod.fst)
    (entered : before.map Prod.fst = owners)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (erases : ops.map forget = word)
    (admitted : ∃ out, Denotes (summarize ops)
      (p.cursor.2 (labelKey r f.negativeId .dupNeg)) out)
    (entry : ∃ tail, p.cursor.2 (labelKey r f.negativeId .dupNeg) = entryBits ++ tail)
    (head : ForcesHead (restrict entryBits (summarize ops)) b) :
    (∃ tail, z.cursor.2 (labelKey r f.negativeId .dupNeg) = b::tail) ∧
    Choice f (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) b ∧
    NativeLamDynamicCheck.Check r f 1
      (before ++ (f.positiveId,f.before.nextId+b.toNat)::after) z.cursor ∧
    ∃ remaining, read (rawMove r.net (labelKey r)) remaining z = some (.var before.length) := by
  obtain ⟨tail,top⟩ := head_at_exit path erases admitted entry head
  obtain ⟨choice,readable⟩ :=
    NativeLamMarkerScope.scoped_choice path.forget initialEnv entered hit terminal b
  refine ⟨⟨tail,top⟩,choice,?_,readable⟩
  simpa only [NativeLamDynamicCheck.Check,terminal,ite_true,top] using choice

/-- A successful literal binder observation of the copied owner
already identifies the old physical binder socket. -/
theorem old_binder_wire (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (terminal : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,next)) :
    r.net.HasWire e (.port f.positiveId 1) := by
  obtain ⟨n,slot,tag,mate,lab⟩ := NativeLamObservedGeometry.raw_nonstuck terminal (by intro h; cases h)
  have eq := NativeLamObservedGeometry.raw_binder_owner mate terminal
  subst n
  rw [(NativeLamIdentityPorts.old_labels edge act wf).1] at lab
  cases Option.some.inj lab
  have move : NativeBalancedFanRead.action (some (.lam,labelKey r f.positiveId .lam))
      f.positiveId slot ctx = (.binder f.positiveId,next) := by
    simpa only [rawMove,mate,(NativeLamIdentityPorts.old_labels edge act wf).1,Option.map_some]
      using terminal
  have slot_eq : slot = 1 := by
    rcases slot with _ | _ | _ | s
    all_goals first | rfl | simp [NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] at move
  exact PassiveReadNormal.mate_wire (slot_eq ▸ mate)

/-- The same head-only fact supplies the target binder layer using the
actual installer. A target itinerary or target read is not a premise;
the selected installed route and frame validity still are. -/
theorem installed_leaf (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    {p z : Point NativeLamIdentityRead.Key} {before after : Frames}
    (path : Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg) p owners word z)
    (initialEnv : p.env = f.positiveId :: after.map Prod.fst)
    (entered : before.map Prod.fst = owners)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (erases : ops.map forget = word)
    (admitted : ∃ out, Denotes (summarize ops)
      (p.cursor.2 (labelKey r f.negativeId .dupNeg)) out)
    (entry : ∃ tail, p.cursor.2 (labelKey r f.negativeId .dupNeg) = entryBits ++ tail)
    (head : ForcesHead (restrict entryBits (summarize ops)) b)
    (valid : Valid r f (before ++ (f.positiveId,f.before.nextId+b.toNat)::after))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId z.cursor.1 = some e') :
    ∃ final, Skip (rawMove u.net (labelKey u)) 1 (e',z.cursor.2) final ∧
      NativeRelationalRead.Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u))
        (NativeLamDynamicRead.Related r f)
        ⟨(before ++ (f.positiveId,f.before.nextId+b.toNat)::after).map Prod.fst,z.cursor⟩
        ⟨(before ++ (f.positiveId,f.before.nextId+b.toNat)::after).map Prod.snd,final⟩ := by
  obtain ⟨⟨_,top⟩,choice,_,_⟩ :=
    leaf_check path initialEnv entered hit terminal erases admitted entry head
  have wire := old_binder_wire edge act (reference_compiled_wellFormed closed pre) terminal
  exact NativeLamDynamicRead.binder_layer closed pre edge act valid b wire transport top choice

end S8S10.PortOrigin.NativeGuardedBinderLeaf
