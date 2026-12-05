import S8S10.NativeLamDynamicFrames
import S8S10.NativeLamIdentityRead

/-! Track only the newest copied lexical frame. Older visits may select
other branches; a successful copied-binder lookup will later rule them out.
No reader result, Choice, global owner renaming, or frame uniqueness is stored.
-/
namespace S8S10.PortOrigin.NativeLamLatestCopiedFrame

open NativeLamFramePositions (Frames)
open NativeLamDynamicFrames (Choice)
open NativeLamIdentityRead (Key)
open FanContext (Context push)

/-- Retained frames defer to the tail. The newest copied frame remembers
only its own branch at the selected key, ignoring all older frames. -/
inductive Tracked (f : Frame) (q : Key) : Frames → Context Key → Prop where
  | nil : Tracked f q [] ctx
  | kept (away : old ≠ f.positiveId) (tail : Tracked f q frames ctx) :
      Tracked f q ((old,new) :: frames) ctx
  | copied (top : ctx q = b :: tail) :
      Tracked f q ((f.positiveId,f.before.nextId+b.toNat) :: frames) ctx

/-- An actual context update that leaves this key unchanged preserves the
latest copied frame; updates at all other keys are unrestricted. -/
theorem Tracked.transport (tracked : Tracked f q frames ctx)
    (same : next q = ctx q) : Tracked f q frames next := by
  induction tracked with
  | nil => exact .nil
  | kept away _ ih => exact .kept away (ih same)
  | copied top => exact .copied (same.trans top)

/-- Retained owner pairs do not change which copied frame is newest. -/
theorem Tracked.retained_cons (tracked : Tracked f q frames ctx) (away : n ≠ f.positiveId) :
    Tracked f q ((n,n) :: frames) ctx := .kept away tracked

/-- A real push establishes a newly entered copied frame independently of
whether older frames were tracked, or which branches those frames chose. -/
theorem Tracked.copied_cons (f : Frame) (q : Key) (frames : Frames)
    (b : Bool) (ctx : Context Key) :
    Tracked f q ((f.positiveId,f.before.nextId+b.toNat) :: frames) (push q b ctx) :=
  .copied (tail := ctx q) (by simp [push])

private theorem choice_of_absent (absent : f.positiveId ∉ frames.map Prod.fst) :
    Choice f frames b := by
  intro pair member same
  exact (absent (List.mem_map.mpr ⟨pair,member,same⟩)).elim

/-- With one occurrence of the old copied owner, the tracked newest frame
is the only queried frame. Its current branch therefore supplies Choice.
The uniqueness premise is local to this binder, not to all owners. -/
theorem Tracked.choice_of_count_one (tracked : Tracked f q frames ctx)
    (one : (frames.map Prod.fst).count f.positiveId = 1) :
    ∃ b tail, ctx q = b :: tail ∧ Choice f frames b := by
  induction tracked with
  | nil => simp at one
  | kept away tracked ih =>
    obtain ⟨b,tail,top,choice⟩ := ih (by simpa [List.count_cons,away] using one)
    refine ⟨b,tail,top,?_⟩
    intro pair member same
    rcases List.mem_cons.mp member with rfl | member
    · exact (away same).elim
    · exact choice pair member same
  | copied top =>
    refine ⟨_,_,top,?_⟩
    apply Choice.cons_copied
    apply choice_of_absent
    apply List.count_eq_zero.mp
    simp only [List.map_cons,List.count_cons_self] at one
    omega

/-- The executable old binder's success supplies the exact occurrence count
needed above. No target reading or branch agreement is assumed. -/
theorem count_one_of_binder_success {f : Frame} {frames : Frames}
    {m : NativeReadCorridorTransfer.Move K}
    (layer : m e ctx = (.binder f.positiveId,next))
    (hit : NativeBalancedFanRead.decode m fuel (frames.map Prod.fst) ctx e = some term) :
    (frames.map Prod.fst).count f.positiveId = 1 := by
  classical
  obtain ⟨i,positions,_⟩ := NativeLamPathEnvironment.binder_singleton layer hit
  rw [← NativeLamPathEnvironment.positions_length_count,positions]
  rfl

end S8S10.PortOrigin.NativeLamLatestCopiedFrame
