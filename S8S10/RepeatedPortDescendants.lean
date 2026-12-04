import S8S10.CheckpointPortDescendants
import S8S10.RepeatedHistoryMeeting

namespace S8S10.PortOrigin.RepeatedPortDescendants

open Source (Addr binderAt)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step)
open RepeatedRecognition (Exposes sourceKey callKey)
open RepeatedMeetings (expected)
open RepeatedLocalHistory (shape subtree binder occurrence)
open RepeatedSource (markAt)
open RepeatedEveryPrefix (sourceInput)
open CheckpointPortDescendants (ancestor edge entries)

def endpoint (port : Lineage.Port) : Mark :=
  let root := Lineage.inserted port.request port.target
  match port.side with
  | .binder => root
  | .body => {root with origin := port.target.origin ++ [.body]}

def leaf (call branch : Bool) := endpoint (expected .body call branch)
def lam (call branch : Bool) := endpoint (expected .binder call branch)

theorem distinguish (c d i j : Bool) : lam c i = lam d j ↔ c = d ∧ i = j := by
  cases c <;> cases d <;> cases i <;> cases j <;> decide

def copied (i : Bool) : Marked :=
  (RepeatedLocalHistory.contractumAt (shape i) []).get (by cases i <;> decide)

theorem copy_at (ran : run RepeatedSource.initial pre = some before)
    (key : sourceKey before cut = some (callKey i)) (fire : step before cut = some s) :
    subtree s cut = some (copied i) := by
  rw [RepeatedLocalHistory.subtree_after_step fire,RepeatedLocalHistory.contractumAt,
    RepeatedLocalHistory.event_shape (FiniteSourceHistory.reach_of_run ran) key]
  cases i <;> rfl

theorem copy_binding (ran : run RepeatedSource.initial pre = some before)
    (key : sourceKey before cut = some (callKey i)) (fire : step before cut = some s) (j : Bool) :
    VariablePortReference.owner s (leaf i j) = some (lam i j) := by
  have local_ : binderAt (copied i).erase (occurrence j) = some (binder j) ∧
      markAt (copied i) (occurrence j) = some (leaf i j) ∧ markAt (copied i) (binder j) = some (lam i j) := by
    cases i <;> cases j <;> decide
  have full_ := LexicalSubterm.marked_under (copy_at ran key fire) local_.1 local_.2.1 local_.2.2
  have path : run (initial RepeatedSource.source) (pre ++ [cut]) = some s := by
    change run RepeatedSource.initial _ = some s
    simp [FiniteSourceHistory.run_append,ran,run,fire]
  exact (VariablePortReference.owner_iff path).mpr ⟨_,_,full_.2.1,full_.2.2,full_.1⟩

/-- Read the two native producers independently. The positive socket may even
    have been exposed by another schedule or by a different dynamic call. -/
def read (s : Marked) (xs : List Addr) (r q : RefState) (positive negative : Nat) (i j : Bool) : Option (List (Addr × Addr)) := do
  let pos ← Lineage.atPort sourceInput ⟨r⟩ positive i
  let neg ← Lineage.atPort sourceInput ⟨q⟩ negative j
  guard (pos.side == .binder && neg.side == .body)
  entries s xs (endpoint neg) (endpoint pos)

theorem decoded (pRun : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (pHere : Exposes r p n c)
    (nRun : Schedule.Steps (RefStep o') k' RepeatedTrace.initial q) (nHere : Exposes q p' n' d) (i j : Bool) :
    read s xs r q p n' i j = entries s xs (leaf d j) (lam c i) := by
  simp [read,(RepeatedEveryPrefix.ports_without_rows pRun pHere i).1,
    (RepeatedEveryPrefix.ports_without_rows nRun nHere j).2,expected,leaf,lam,guard]

/-- For every source and native prefix exposing their respective producers and
    every finite legal continuation, compute the complete current binding set.
    A surviving variable names just its own call and branch. No affine condition. -/
theorem physical (pRun : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (pHere : Exposes r p n c)
    (nRun : Schedule.Steps (RefStep o') k' RepeatedTrace.initial q) (nHere : Exposes q p' n' d)
    (ran : run RepeatedSource.initial pre = some before) (key : sourceKey before cut = some (callKey d))
    (fire : step before cut = some s) (suffix_ : run s xs = some u) (i j : Bool) :
    ∃ rows, read s xs r q p n' i j = some rows ∧ ∀ v b,
      (v,b) ∈ rows ↔ binderAt u.erase v = some b ∧ ancestor s xs v = some (leaf d j) ∧ c = d ∧ i = j := by
  obtain ⟨image,go,_⟩ := CheckpointPortDescendants.replay suffix_
  obtain ⟨rows,got⟩ := Option.isSome_iff_exists.mp (show (entries s xs (leaf d j) (lam c i)).isSome by simp [entries,go])
  refine ⟨rows,(decoded pRun pHere nRun nHere i j).trans got,fun v b => ?_⟩
  rw [CheckpointPortDescendants.entries_iff got]
  have start : run (initial RepeatedSource.source) (pre ++ [cut]) = some s := by
    change run RepeatedSource.initial _ = some s
    simp [FiniteSourceHistory.run_append,ran,run,fire]
  have old := copy_binding ran key fire j
  constructor
  · intro h
    obtain ⟨bound,var,_⟩ := (CheckpointPortDescendants.edge_iff suffix_).mp h
    have same := Option.some.inj ((CheckpointPortDescendants.old_binding start h).symm.trans old)
    exact ⟨bound,var,(distinguish ..).mp same⟩
  · rintro ⟨bound,var,rfl,rfl⟩
    exact (CheckpointPortDescendants.selected start suffix_ bound var).mpr old

end S8S10.PortOrigin.RepeatedPortDescendants
