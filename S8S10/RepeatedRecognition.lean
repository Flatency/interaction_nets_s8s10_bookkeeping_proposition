import S8S10.RepeatedMeetings

namespace S8S10.PortOrigin.RepeatedRecognition

open Lineage (Label)
open RepeatedMeetings (input)
open RepeatedSource (inputI siteF sharedInnerCut)

/-- The two source residuals consumed at a duplication, before either of its
    fronts exists. No output labels, auxiliary slots, or allocator IDs. -/
structure CopyKey where
  object : Development.Mark
  binder : Development.Mark
  deriving Repr, DecidableEq

def callKey (i : Bool) : CopyKey :=
  ⟨⟨inputI, [siteF i]⟩, ⟨sharedInnerCut ++ [.fn], [siteF i]⟩⟩

/-- Read the argument and the function binder at a marked source β-redex. -/
def sourceKey (term : Development.Marked) (cut : Source.Addr) : Option CopyKey := do
  return ⟨← RepeatedSource.markAt term (cut ++ [.arg]),
          ← RepeatedSource.markAt term (cut ++ [.fn])⟩

theorem source_keys (i : Bool) :
    sourceKey (RepeatedSource.eventInput i) (RepeatedSource.innerAfter i) = some (callKey i) ∧
    sourceKey (if i then RepeatedSource.bothCallsRightFirst else RepeatedSource.rightInnerFirst)
      (RepeatedSource.innerAfter i) = some (callKey i) := by
  cases i <;> decide

def parents (past : List Frame) (f : Frame) : Option CopyKey := do
  let book := Lineage.history input past
  let .syntax object ← book.lookup f.positiveId | none
  let moving ← book.lookup f.negativeId
  let q ← moving.request
  return ⟨object, q.binder⟩

/-- Follow the two original LAM sockets into the actual patch. The value of
    the oracle argument is immaterial for this native rule. -/
def frontPair (f : Frame) : Option (Nat × Nat) := do
  let rhs ← nativeRhs false .lam .dupNeg
  let .port binder 0 ← Readback.mate rhs (.pin 0) | none
  let .port body 0 ← Readback.mate rhs (.pin 1) | none
  return (f.before.nextId + binder, f.before.nextId + body)

def atBirth (f : Frame) (p n : Nat) : Prop :=
  f.action.positive = .lam ∧ f.action.negative = .dupNeg ∧
  frontPair f = some (p,n)

instance (f p n) : Decidable (atBirth f p n) := by unfold atBirth; infer_instance

theorem atBirth_layout : atBirth f p n ↔ f.action.positive = .lam ∧ f.action.negative = .dupNeg ∧
    p = f.before.nextId + 2 ∧ n = f.before.nextId + 3 := by
  have shape : frontPair f = some (f.before.nextId + 2, f.before.nextId + 3) := rfl
  simp [atBirth, shape, eq_comm]

def survived (f : Frame) (p n : Nat) : Prop :=
  (p, .dupPos) ∈ f.before.nodes ∧ (n, .dupNeg) ∈ f.before.nodes ∧
  p ≠ f.positiveId ∧ p ≠ f.negativeId ∧ n ≠ f.positiveId ∧ n ≠ f.negativeId

instance (f p n) : Decidable (survived f p n) := by unfold survived; infer_instance

/-- Trace the current pair to a common birth, stopping at consumption or
    reallocation. Neither front's provenance is queried. -/
def birthKey : List Frame → Nat → Nat → Option CopyKey
  | [], _, _ => none
  | f :: past, p, n =>
    if atBirth f p n then parents past f
    else if survived f p n then birthKey past p n else none

def Exposes (r : RefState) (p n : Nat) (i : Bool) : Prop :=
  ActiveAt nativeSignature r.net p n .dupPos .dupNeg ∧ birthKey r.past p n = some (callKey i)

/-- Exactly one common birth is sought along each candidate's uninterrupted
    residence. This equivalence gives the criterion directly as a causal event
    and an arbitrary suffix, independently of the backward search algorithm. -/
theorem birthKey_iff {past : List Frame} : birthKey past p n = some key ↔
    ∃ newer f older, past = newer ++ f :: older ∧ (∀ g ∈ newer, survived g p n) ∧
      atBirth f p n ∧ parents older f = some key := by
  have exclusive (g : Frame) (birth : atBirth g p n) (kept : survived g p n) : False :=
    g.before.fresh_disjoint kept.1 2 (atBirth_layout.mp birth).2.2.1
  induction past with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨newer,f,older,eq,_⟩
      cases newer <;> contradiction
  | cons g past ih =>
    constructor
    · intro hit
      rw [birthKey] at hit
      split at hit
      · exact ⟨[],g,past,rfl,by simp,by assumption,hit⟩
      · split at hit
        · obtain ⟨newer,f,older,rfl,keep,birth,parents⟩ := ih.mp hit
          exact ⟨g :: newer,f,older,rfl,by simpa using And.intro (by assumption : survived g p n) keep,
            birth,parents⟩
        · contradiction
    · rintro ⟨newer,f,older,eq,keep,birth,parents⟩
      cases newer with
      | nil =>
        cases eq
        simp [birthKey, birth, parents]
      | cons h tail =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have kept := keep g (by simp)
        have noBirth := fun b => exclusive g b kept
        rw [birthKey, if_neg noBirth, if_pos kept]
        exact ih.mpr ⟨tail,f,older,rfl,fun a m => keep a (by simp [m]),birth,parents⟩

theorem callKey_injective {i j : Bool} (h : callKey i = callKey j) : i = j := by
  cases i <;> cases j <;> first | rfl | contradiction

theorem unique_call (a : Exposes r p n i) (b : Exposes r p n j) : i = j :=
  callKey_injective (Option.some.inj (a.2.symm.trans b.2))

/-- Both pairs are live, and their birth events denote one source call.
    Each side resolves its own graph handles within its own execution. -/
def SameMeeting (r : RefState) (p n : Nat) (s : RefState) (p' n' : Nat) : Prop :=
  ∃ i, Exposes r p n i ∧ Exposes s p' n' i

theorem sameMeeting_iff (first : Exposes r p n i) (second : Exposes s p' n' j) :
    SameMeeting r p n s p' n' ↔ i = j := by
  constructor
  · rintro ⟨_, h, h'⟩
    exact (unique_call first h).trans (unique_call h' second)
  · rintro rfl
    exact ⟨i, first, second⟩

end S8S10.PortOrigin.RepeatedRecognition
