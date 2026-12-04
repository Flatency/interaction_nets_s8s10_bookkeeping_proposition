import S8S10.RepeatedLocalHistory
import S8S10.SourceHistoryLog
import S8S10.LineageSourceHistory

namespace S8S10.PortOrigin.RepeatedHistoryMeeting
open Development (Marked)
open Source (Addr)
open RepeatedRecognition (sourceKey callKey Exposes)
open RepeatedLocalHistory (subtree wires binder occurrence)
open RepeatedMeetings (expected)
open RepeatedEveryPrefix (sourceInput)

/-- At the named copy event retain only its actual contractum in local
    coordinates. Later reductions in this program may destroy that contractum. -/
def emit (i : Bool) (before : Marked) (cut : Addr) (after : Marked) : Option Marked :=
  if sourceKey before cut = some (callKey i) then subtree after cut else none

def Seen (moves : List Addr) (i : Bool) (part : Marked) : Prop :=
  ∃ observations, FiniteSourceHistory.log (emit i) RepeatedSource.initial moves =
    some observations ∧ part ∈ observations

/-- The short history contracts only the first call. The longer history also
    reduces the other call and contracts the observed I I before stopping. -/
theorem two_source_histories :
    let a := RepeatedSource.innerAfter false
    let b := RepeatedSource.innerAfter true
    let short := [[], a, a]
    let long := [[], b, b, b, a, a, a]
    ∃ part, Seen short false part ∧ Seen long false part ∧
      FiniteSourceHistory.run RepeatedSource.initial short ≠
        FiniteSourceHistory.run RepeatedSource.initial long := by
  let a := RepeatedSource.innerAfter false
  let part := (RepeatedLocalHistory.contractumAt RepeatedSource.beforeInner a).get (by decide)
  refine ⟨part, ⟨[part],by decide,by simp⟩, ⟨[part],by decide,by simp⟩, by decide⟩

theorem observed_wires (seen : Seen moves i part) (j l : Bool) :
    wires part (some (expected .binder i j)) (some (expected .body i l)) =
      some (if j == l then [(occurrence l, binder j)] else []) := by
  obtain ⟨_, ok, hit⟩ := seen
  obtain ⟨_, cut, _, t, u, _, prefixRun, fired, recorded⟩ :=
    (FiniteSourceHistory.mem_log_iff ok).mp hit
  unfold emit at recorded
  split at recorded
  · rename_i key
    have front := (RepeatedLocalHistory.subtree_after_step fired).symm.trans recorded
    simpa [front] using
      RepeatedLocalHistory.local_wires (FiniteSourceHistory.reach_of_run prefixRun) key j l
  · contradiction

/-- Interpret the actual four physical ports using the local source fragment
    retained by this source schedule. No global residual table is supplied. -/
def probe (part : Marked) (r : RefState) (p n : Nat) (j l : Bool) :=
  wires part (Lineage.atPort sourceInput ⟨r⟩ p j) (Lineage.atPort sourceInput ⟨r⟩ n l)

theorem physical_wires (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : Exposes r p n i) (seen : Seen moves i part) (j l : Bool) :
    probe part r p n j l = some (if j == l then [(occurrence l, binder j)] else []) := by
  unfold probe
  rw [(RepeatedEveryPrefix.ports_without_rows pre pair j).1,
    (RepeatedEveryPrefix.ports_without_rows pre pair l).2]
  exact observed_wires seen j l

theorem same_wires (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pre' : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r')
    (pair : Exposes r p n i) (pair' : Exposes r' p' n' i)
    (seen : Seen moves i part) (seen' : Seen moves' i part') (j l : Bool) :
    probe part r p n j l = probe part' r' p' n' j l :=
  (physical_wires pre pair seen j l).trans (physical_wires pre' pair' seen' j l).symm

def binding (part : Marked) (r : RefState) (p n : Nat) (j l : Bool) : Prop :=
  (probe part r p n j l).any (fun ws => !ws.isEmpty) = true

theorem requires_ann (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : Exposes r p n i) (seen : Seen moves i part) (choice : Bool) :
    PreservesBinding (binding part r p n) choice ↔ choice = true := by
  have diag (j l) : binding part r p n j l ↔ j = l := by
    unfold binding
    rw [physical_wires pre pair seen]
    cases j <;> cases l <;> decide
  cases choice
  · constructor
    · intro h
      exact (diag false true).mp ((h false true).mp (by decide))
    · intro h; contradiction
  · simp [PreservesBinding, Patch.supports_ann, diag]

end S8S10.PortOrigin.RepeatedHistoryMeeting
