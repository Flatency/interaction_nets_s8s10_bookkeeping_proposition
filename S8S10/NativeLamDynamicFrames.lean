import S8S10.NativeLamFramePositions
import S8S10.NativeLamCopyPorts

/-! Valid dynamic lexical frames for an actual lambda copy. Retained
    residents keep their owner ID; distinct visits to the copied old owner
    may choose different new owners. Only a copied-binder query imposes Choice. -/
namespace S8S10.PortOrigin.NativeLamDynamicFrames

open NativeLamFramePositions (Frames Selected)
open NativeLamCopyPorts (lambdaCopy)

/-- A frame pair records one retained owner or one selected copied owner.
    The retained case is grounded in the actual old net's residents. -/
inductive Pairing (r : RefState) (f : Frame) : Nat → Nat → Prop where
  | kept (live : (n,tag) ∈ r.net.nodes) (hp : n ≠ f.positiveId)
      (hn : n ≠ f.negativeId) : Pairing r f n n
  | copied (b : Bool) : Pairing r f f.positiveId (f.before.nextId + b.toNat)

/-- Every frame occurrence has a legal origin. Repeated old owners are
    allowed and need not have the same new partner. -/
def Valid (r : RefState) (f : Frame) (frames : Frames) : Prop :=
  ∀ pair ∈ frames, Pairing r f pair.1 pair.2

/-- This particular copied-binder query selects the same new branch for
    every occurrence of the old copied owner. Other frames are unrestricted. -/
def Choice (f : Frame) (frames : Frames) (b : Bool) : Prop :=
  ∀ pair ∈ frames, pair.1 = f.positiveId → pair.2 = f.before.nextId + b.toNat

instance instDecidableChoice (f : Frame) (frames : Frames) (b : Bool) :
    Decidable (Choice f frames b) := by
  unfold Choice
  infer_instance

theorem Valid.nil : Valid r f [] := by
  intro pair member
  contradiction

theorem Valid.cons (head : Pairing r f old new) (tail : Valid r f frames) :
    Valid r f ((old,new) :: frames) := by
  intro pair member
  rcases List.mem_cons.mp member with rfl | member
  · exact head
  · exact tail pair member

theorem Choice.nil : Choice f [] b := by
  intro pair member
  contradiction

/-- A retained frame cannot add an occurrence of the copied owner. -/
theorem Choice.cons_kept (tail : Choice f frames b) (away : n ≠ f.positiveId) :
    Choice f ((n,n) :: frames) b := by
  intro pair member same
  rcases List.mem_cons.mp member with rfl | member
  · exact False.elim (away same)
  · exact tail pair member same

/-- Adding the branch currently selected by the query preserves Choice. -/
theorem Choice.cons_copied (tail : Choice f frames b) :
    Choice f ((f.positiveId,f.before.nextId+b.toNat) :: frames) b := by
  intro pair member same
  rcases List.mem_cons.mp member with rfl | member
  · rfl
  · exact tail pair member same

/-- Allocator freshness follows from the actual firing and old residency,
    independently of the old request's front flag. -/
theorem resident_ne_copy (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (live : (n,tag) ∈ r.net.nodes) (b : Bool) : n ≠ f.before.nextId+b.toNat := by
  have bound := r.net.lt_nextId_of_mem live
  rw [← (NativeLamCopyPorts.after_fire edge act).1] at bound
  omega

/-- Any retained binder automatically has the same positional membership
    on the two sides of every valid frame. No leaf condition is needed. -/
theorem retained_query (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (live : (n,tag) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (_hn : n ≠ f.negativeId) : Selected frames n n := by
  intro ⟨old,new⟩ member
  have paired := valid (old,new) member
  cases paired with
  | kept => exact Iff.rfl
  | copied b =>
    constructor
    · intro same
      exact False.elim (hp same.symm)
    · intro same
      exact False.elim (resident_ne_copy edge act live b same.symm)

/-- Choice is exactly the additional direction needed for the copied
    query. The reverse direction comes from actual allocator freshness:
    no retained frame can point to the chosen new lambda. -/
theorem copied_query (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (choice : Choice f frames b) :
    Selected frames f.positiveId (f.before.nextId+b.toNat) := by
  intro ⟨old,new⟩ member
  have paired := valid (old,new) member
  constructor
  · exact choice (old,new) member
  · intro same
    cases paired with
    | kept live hp hn => exact False.elim (resident_ne_copy edge act live b same)
    | copied => rfl

end S8S10.PortOrigin.NativeLamDynamicFrames
