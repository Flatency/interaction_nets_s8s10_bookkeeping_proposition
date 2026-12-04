import S8S10.RepeatedBinderOffspring
import S8S10.RepeatedBinderHistory
import S8S10.GroupedStackOrder

namespace S8S10.PortOrigin.RepeatedCommSourceKeys

open RepeatedBinderOffspring (originalFront copiedFork)
open RepeatedBinderHistory (window wires positive negative expected Exposes)
open RepeatedSource (siteF siteX markAt)

/-- Request names for this binder crossing. The argument of `copied` selects
    a use of the outer variable in the source syntax. -/
inductive Key where
  | outer
  | copied (call : Bool)
  deriving Repr, DecidableEq

def request : Key → Lineage.Request
  | .outer => originalFront
  | .copied i => copiedFork i

def recognize (q : Lineage.Request) : Option Key :=
  if q = originalFront then some .outer
  else if q = copiedFork false then some (.copied false)
  else if q = copiedFork true then some (.copied true)
  else none

theorem recognize_original : recognize originalFront = some .outer := by decide

theorem recognize_copied (i : Bool) : recognize (copiedFork i) = some (.copied i) := by
  cases i <;> decide

theorem recognize_iff : recognize q = some k ↔ q = request k := by
  constructor
  · intro h
    unfold recognize at h
    split at h <;> first | (cases h; assumption) | skip
    split at h <;> first | (cases h; assumption) | skip
    split at h <;> first | (cases h; assumption) | contradiction
  · rintro rfl
    cases k with
    | outer => exact recognize_original
    | copied => exact recognize_copied _

/-- Comparison map to grouped records. The source requests themselves contain
    marks and uses only. Neither this encoding nor a physical graph is consulted
    by the source-side decoder below. -/
def encode : Key → GroupedStackOrder.Key
  | .outer => (.source originalFront.binder.origin,siteF true)
  | .copied i =>
    (.copy (.source originalFront.binder.origin) [siteF i] (.source RepeatedBinderPorts.xBinder.origin),siteX true)

theorem encode_injective : Function.Injective encode := by
  intro a b
  cases a with
  | outer => cases b <;> simp [encode]
  | copied i => cases b with
    | outer => simp [encode]
    | copied j => cases i <;> cases j <;> decide

/-- Interpreting a comparison key as marked source occurrences recovers the
    lexical binder with its complete call history, and the second ordered use
    of this binary fork names its cut. -/
theorem encode_marks (k : Key) :
    (encode k).1.marks = [(request k).binder] ∧ (encode k).2 = (request k).uses.second := by
  cases k with
  | outer => decide
  | copied i => cases i <;> decide

/-- Read two variable occurrences and the binders obtained from de Bruijn
    lookup inside the saved shell. Accept the fork only if both occurrences
    have the call history of their common binder. -/
def fromHistory (moves : List Source.Addr) (i : Bool) : Option Lineage.Request := do
  let w ← window moves (positive i)
  let left ← (← wires moves (positive i) (negative false)).head?
  let right ← (← wires moves (positive i) (negative true)).head?
  let owner ← markAt w.term left.binder
  let other ← markAt w.term right.binder
  let l ← markAt w.term left.occurrence
  let r ← markAt w.term right.occurrence
  guard (owner == other && l.copies == owner.copies && r.copies == owner.copies)
  return ⟨owner,⟨l.origin,r.origin⟩⟩

/-- Independent finite source expansions exposing both copied lambdas recover
    the respective request directly, before any graph readback. -/
theorem history_request (seen : Exposes moves) (i : Bool) :
    fromHistory moves i = some (copiedFork i) := by
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (seen i)
  have left := RepeatedBinderHistory.window_marks hit false
  have right := RepeatedBinderHistory.window_marks hit true
  simp only [fromHistory,hit,RepeatedBinderHistory.source_wires seen]
  change (do
    let owner ← markAt w.term []
    let other ← markAt w.term []
    let l ← markAt w.term (expected i false).occurrence
    let r ← markAt w.term (expected i true).occurrence
    guard (owner == other && l.copies == owner.copies && r.copies == owner.copies)
    return (⟨owner,⟨l.origin,r.origin⟩⟩ : Lineage.Request)) = some (copiedFork i)
  rw [left.1,left.2,right.2]
  cases i <;> rfl

theorem same_initial_fork (i j : Bool) :
    (copiedFork i).binder.origin = (copiedFork j).binder.origin ∧
    (copiedFork i).uses = (copiedFork j).uses ∧
    ((copiedFork i).binder = (copiedFork j).binder ↔ i = j) := by
  cases i <;> cases j <;> decide

theorem histories_agree_iff (left : Exposes first) (right : Exposes second) (i j : Bool) :
    fromHistory first i = fromHistory second j ↔ i = j := by
  rw [history_request left,history_request right]
  cases i <;> cases j <;> decide

theorem encode_from_history (seen : Exposes moves) (i : Bool) :
    (fromHistory moves i).map (fun q => ([q.binder],q.uses.second)) =
      some ((encode (.copied i)).1.marks,(encode (.copied i)).2) := by
  obtain ⟨marks,cut⟩ := encode_marks (.copied i)
  rw [history_request seen,marks,cut]
  rfl

/-- Both names are obtained on the native COMM outputs from their actual
    lineage labels. The copied output equals the independently decoded source
    request for the same use of f. -/
theorem offspring_source (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (step : RefFire o' r f u) (pair : RepeatedBinderPorts.matches r f.positiveId f.negativeId = true)
    (comm : f.action = actionOf .dupPos .dupNeg false) (seen : Exposes moves) (i : Bool) :
    let labels := Lineage.history RepeatedEveryPrefix.sourceInput u.past
    ((labels.lookup (f.before.nextId + i.toNat)).bind Lineage.Label.request) = fromHistory moves i ∧
      (((labels.lookup (f.before.nextId + (2 + i.toNat))).bind Lineage.Label.request).bind recognize) =
        some .outer := by
  obtain ⟨fork,front⟩ := RepeatedBinderOffspring.offspring pre step pair comm i
  dsimp only
  rw [fork,front,history_request seen]
  exact ⟨rfl,recognize_original⟩

end S8S10.PortOrigin.RepeatedCommSourceKeys
