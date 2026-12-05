import S8S10.NativeLamLatestCopiedFrame
import S8S10.NativeLamFanStack

/-! A temporarily consumed copy bit is kept in a producer branch cursor,
not asserted to remain on the executable stack. The virtual restored stack
tracks the latest copied lexical frame until the physical branch pushes
the same bit back. No variable-leaf head test or reader result is stored. -/
namespace S8S10.PortOrigin.NativeLamPendingFrame

open NativeLamLatestCopiedFrame (Tracked)
open NativeLamFramePositions (Frames)
open NativeLamIdentityRead (Key)
open NativeBalancedFanRead (setStack)
open FanContext (Context push)

/-- `b` is the branch carried by the actual producer cursor. While its bit
is absent from `ctx`, adding it virtually recovers the tracked latest frame.
A physical transition must establish which branch cursor supplies `b`. -/
def Pending (f : Frame) (q : Key) (frames : Frames) (b : Bool) (ctx : Context Key) : Prop :=
  Tracked f q frames (push q b ctx)

/-- The actual positive-fan pop lends its selected bit to the branch cursor.
The post-pop executable stack need not still expose that bit. -/
theorem Pending.borrow (tracked : Tracked f q frames ctx) (top : ctx q = b::tail) :
    Pending f q frames b (setStack ctx q tail) := by
  unfold Pending
  simpa only [NativeLamFanStack.push_setStack_of_cons top] using tracked

/-- A retained lambda entered while the bit is pending preserves the
virtual latest frame, adding exactly its actual owner occurrence. -/
theorem Pending.retained_cons (pending : Pending f q frames b ctx)
    (away : n ≠ f.positiveId) : Pending f q ((n,n)::frames) b ctx :=
  Tracked.kept away pending

/-- While pending, all other request stacks may change. Only the borrowed
key's remaining tail is kept for this local corridor transition. -/
theorem Pending.transport (pending : Pending f q frames b ctx)
    (same : next q = ctx q) : Pending f q frames b next := by
  apply Tracked.transport pending
  simp only [push,ite_true,same]

/-- A real matching push returns to the ready tracked state. This theorem
does not itself posit that the physical reader performs that push. -/
theorem Pending.release (pending : Pending f q frames b ctx) :
    Tracked f q frames (push q b ctx) := pending

/-- The same interface applies when a physical layer already supplies its
resulting stack equation, without requiring other stacks to be equal. -/
theorem Pending.release_of_stack (pending : Pending f q frames b ctx)
    (restored : next q = b::ctx q) : Tracked f q frames next := by
  apply Tracked.transport pending
  simpa only [push,ite_true] using restored

/-- At the actual positive result fan, the auxiliary port records the
borrowed branch independently of the post-pop stack. -/
def AtResult (f : Frame) (q : Key) (frames : Frames) (producer : Frame)
    (e : Endpoint) (ctx : Context Key) : Prop :=
  ∃ b, e = .port (producer.before.nextId+3) (b.toNat+1) ∧ Pending f q frames b ctx

theorem at_result_after_pop (producer : Frame)
    (tracked : Tracked f q frames ctx) (top : ctx q = b::tail) :
    AtResult f q frames producer (.port (producer.before.nextId+3) (b.toNat+1))
      (setStack ctx q tail) :=
  ⟨b,rfl,Pending.borrow tracked top⟩

/-- A real producer auxiliary cannot ambiguously encode two branch bits. -/
theorem result_branch_injective (producer : Frame) (b c : Bool)
    (same : Endpoint.port (producer.before.nextId+3) (b.toNat+1) =
      .port (producer.before.nextId+3) (c.toNat+1)) : b = c := by
  cases b <;> cases c <;> simp_all

/-- Pending genuinely permits an empty physical request stack even when
there is a copied lexical frame; ready Tracked would reject this state.
This is a local state distinction, not a root-read counterexample. -/
theorem pending_without_ready (f : Frame) (q : Key) (frames : Frames)
    (b : Bool) (ctx : Context Key) (empty : ctx q = []) :
    Pending f q ((f.positiveId,f.before.nextId+b.toNat)::frames) b ctx ∧
    ¬ Tracked f q ((f.positiveId,f.before.nextId+b.toNat)::frames) ctx := by
  constructor
  · exact Tracked.copied (tail := ctx q) (by simp [push])
  · intro ready
    generalize eq : ((f.positiveId,f.before.nextId+b.toNat)::frames) = all at ready
    cases ready with
    | nil => cases eq
    | kept away _ =>
      exact away (congrArg Prod.fst (List.cons.inj eq).1).symm
    | copied top => rw [empty] at top; cases top

end S8S10.PortOrigin.NativeLamPendingFrame
