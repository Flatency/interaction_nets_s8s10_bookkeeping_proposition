import S8S10.FanContext
import S8S10.RepeatedHistoryMeeting
import S8S10.OpenHistoryMeeting

namespace S8S10.PortOrigin.SourceFanContext

open Development (Mark)
open FanContext (Across Exact)
open RepeatedEveryPrefix (sourceInput)

/-- Name the stack by the lexical owner of a requesting use, in the dynamic
    invocation recorded on that use. The physical fan address is absent. -/
def owner (src : Term) (use : Mark) : Option Mark := do
  return ⟨← Source.binderAt src use.origin, use.copies⟩

def repeatedNames (r : RefState) (p n : Nat) (a b : Bool) : Option (Mark × Mark) := do
  let pos ← Lineage.atPort sourceInput ⟨r⟩ p a
  let neg ← Lineage.atPort sourceInput ⟨r⟩ n b
  return (← owner sourceInput.source pos.request, ← owner sourceInput.source neg.request)

private def inputOwner (leaf : RequestLeaf) : Option Mark := do
  let .useSite use := leaf | none
  owner Source.openSource ⟨use,[]⟩

/-- This decoder certifies both parents are original input requests. Their
    copy histories start empty at those births. -/
def openNames (r : RefState) (p n : Nat) (a b : Bool) : Option (Mark × Mark) := do
  let ports ← decode Trace.openStart.net (.port 0 0) Source.openSource r p n
  return (← inputOwner (ports.pos.get a).leaf, ← inputOwner (ports.neg.get b).leaf)

theorem repeated_names (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (live : RepeatedRecognition.Exposes r p n call) (a b : Bool) :
    let key := (RepeatedRecognition.callKey call).binder
    repeatedNames r p n a b = some (key,key) := by
  unfold repeatedNames
  rw [(RepeatedEveryPrefix.ports_without_rows pre live a).1,
    (RepeatedEveryPrefix.ports_without_rows pre live b).2]
  cases call <;> cases a <;> cases b <;> rfl

theorem open_names (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (a b : Bool) :
    openNames r p n a b = some (⟨Source.originalU,[]⟩,⟨Source.originalX,[]⟩) := by
  unfold openNames
  rw [(First.open_first o (First.before_of_history pre first) live).2]
  cases a <;> cases b <;> rfl

/-- The physical decoder returns keys. Existential path support must then
    agree cell by cell with an independently computed source binding. -/
def Corresponds (names : Option (Mark × Mark)) (binding : Bool → Bool → Prop) : Prop :=
  ∃ p n, names = some (p,n) ∧ ∀ i j, (∃ s t, Across p n i j s t) ↔ binding i j

theorem Corresponds.transfer (corr : Corresponds names binding) (found : names = some (p,n))
    (choice : Bool) : Exact p n choice ↔ PreservesBinding binding choice := by
  obtain ⟨u,v,keys,cells⟩ := corr
  cases Option.some.inj (keys.symm.trans found)
  exact FanContext.exact_iff_preserves cells choice

/-- All source histories exposing this call, all physical prefixes exposing
    this birth, either auxiliary for extracting each request name. -/
theorem repeated (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (live : RepeatedRecognition.Exposes r p n call)
    (seen : RepeatedHistoryMeeting.Seen moves call part) (a b : Bool) :
    Corresponds (repeatedNames r p n a b) (RepeatedHistoryMeeting.binding part r p n) := by
  refine ⟨_,_,repeated_names pre live a b,fun i j => ?_⟩
  rw [FanContext.support_iff]
  simp only [decide_true,Patch.supports_ann,RepeatedHistoryMeeting.binding,
    RepeatedHistoryMeeting.physical_wires pre live seen]
  cases i <;> cases j <;> decide

theorem open_crossing (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (seen : OpenLocalHistory.Exposes moves) (a b : Bool) :
    Corresponds (openNames r p n a b) (OpenHistoryMeeting.binding moves r p n) := by
  refine ⟨_,_,open_names pre first live a b,fun i j => ?_⟩
  rw [FanContext.support_iff]
  have diff : (⟨Source.originalU,[]⟩ : Mark) ≠ ⟨Source.originalX,[]⟩ := by decide
  simp [diff, Patch.supports_comm, OpenHistoryMeeting.binding,
    OpenHistoryMeeting.physical_wires pre first live seen]

/-- Identifying the two calls by the static address loses an off-diagonal
    stack test. This compares the names; it requires no physical cross-call redex. -/
theorem forgetting_calls :
    let left := (RepeatedRecognition.callKey false).binder
    let right := (RepeatedRecognition.callKey true).binder
    left.origin = right.origin ∧ (∃ s t, Across left right false true s t) ∧
      ¬ ∃ s t, Across left.origin right.origin false true s t := by
  dsimp only
  constructor
  · rfl
  constructor
  · rw [FanContext.support_iff]
    decide
  · rw [FanContext.support_iff]
    decide

end S8S10.PortOrigin.SourceFanContext
