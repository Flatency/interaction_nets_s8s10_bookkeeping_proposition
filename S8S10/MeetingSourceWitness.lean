import S8S10.RepeatedHistoryMeeting
import S8S10.OpenHistoryMeeting

namespace S8S10.PortOrigin.MeetingSourceWitness

open Source (Addr)
open Development (Marked)

/-- Read the first contractum recorded for this call. The log validates the
    whole script, including all steps after the matching contraction. -/
def readRepeated (moves : List Addr) (i : Bool) : Option Marked :=
  (FiniteSourceHistory.log (RepeatedHistoryMeeting.emit i) RepeatedSource.initial moves).bind
    List.head?

theorem readRepeated_seen (found : readRepeated moves i = some part) :
    RepeatedHistoryMeeting.Seen moves i part := by
  unfold readRepeated at found
  cases logged : FiniteSourceHistory.log (RepeatedHistoryMeeting.emit i) RepeatedSource.initial moves with
  | none => simp [logged] at found
  | some saved =>
    cases saved with
    | nil => simp [logged] at found
    | cons head tail =>
      have eq : head = part := by simpa [logged] using found
      exact ⟨_, logged, by simp [eq]⟩

theorem readRepeated_available :
    (readRepeated moves i).isSome = true ↔ ∃ part, RepeatedHistoryMeeting.Seen moves i part := by
  constructor
  · intro h
    obtain ⟨part, found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨part, readRepeated_seen found⟩
  · rintro ⟨part, saved, logged, member⟩
    cases saved with
    | nil => contradiction
    | cons head tail => simp [readRepeated, logged]

theorem readRepeated_legal (found : readRepeated moves i = some part) :
    ∃ t, FiniteSourceHistory.run RepeatedSource.initial moves = some t ∧
      RepeatedSource.source.Reduces t.erase := by
  obtain ⟨saved, logged, _⟩ := readRepeated_seen found
  have legal := FiniteSourceHistory.log_legal (emit := RepeatedHistoryMeeting.emit i)
    moves RepeatedSource.initial
  rw [logged] at legal
  obtain ⟨t, ran⟩ := Option.isSome_iff_exists.mp legal.symm
  exact ⟨t, ran, (FiniteSourceHistory.reach_of_run ran).erase⟩

/-- Each outer use has its own saved frame. Their absolute positions and
    the moments at which they were observed may differ. -/
def readOpen (moves : List Addr) : Option (OpenLocalHistory.Window × OpenLocalHistory.Window) := do
  return (← OpenLocalHistory.window moves false, ← OpenLocalHistory.window moves true)

theorem readOpen_available :
    (readOpen moves).isSome = true ↔ OpenLocalHistory.Exposes moves := by
  unfold readOpen OpenLocalHistory.Exposes
  cases hl : OpenLocalHistory.window moves false <;>
    cases hr : OpenLocalHistory.window moves true <;>
    simp [hl, hr, Bool.forall_bool]

/-- One finite example for the repeated source. Each call first exposes its
    inner redex and then contracts it at the same current address. -/
def repeatedMoves : List Addr :=
  let a := RepeatedSource.innerAfter false
  let b := RepeatedSource.innerAfter true
  [[], a, a, b, b]

private theorem repeated_found (i : Bool) : (readRepeated repeatedMoves i).isSome = true := by
  cases i <;> decide

def repeatedPart (i : Bool) : Marked :=
  (readRepeated repeatedMoves i).get (repeated_found i)

theorem repeatedSeen (i : Bool) :
    RepeatedHistoryMeeting.Seen repeatedMoves i (repeatedPart i) :=
  readRepeated_seen (Option.some_get (repeated_found i)).symm

/-- The first saved window has disappeared before the second one is born. -/
def openMoves : List Addr := OpenLocalHistory.staggered

theorem openSeen : OpenLocalHistory.Exposes openMoves := OpenLocalHistory.orders_expose.2.2

/-- Every recognized repeated call in a legal graph prefix has a finite
    source witness whose saved term answers every query on these ports. -/
theorem repeated_target_available
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : RepeatedRecognition.Exposes r p n i) :
    ∃ moves part, RepeatedHistoryMeeting.Seen moves i part ∧
      ∀ j l, (RepeatedHistoryMeeting.probe part r p n j l).isSome = true := by
  refine ⟨repeatedMoves, repeatedPart i, repeatedSeen i, ?_⟩
  intro j l
  rw [RepeatedHistoryMeeting.physical_wires pre pair (repeatedSeen i)]
  rfl

theorem open_target_available
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    ∃ moves, OpenLocalHistory.Exposes moves ∧
      ∀ i j, (OpenHistoryMeeting.probe moves r p n i j).isSome = true := by
  refine ⟨openMoves, openSeen, ?_⟩
  intro i j
  rw [OpenHistoryMeeting.physical_wires pre first pair openSeen]
  rfl

end S8S10.PortOrigin.MeetingSourceWitness
