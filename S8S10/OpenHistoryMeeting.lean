import S8S10.OpenLocalHistory

namespace S8S10.PortOrigin.OpenHistoryMeeting
open Source (Addr)
open OpenLocalHistory (Exposes)

/-- Name the physical slots by following their births, then look up the
    lexical wire in the two local source windows saved by this history. -/
def probe (moves : List Addr) (r : RefState) (p n : Nat) (i j : Bool) :
    Option (List OpenLocalHistory.Wire) := do
  let slots ← decode Trace.openStart.net (.port 0 0) Source.openSource r p n
  OpenLocalHistory.wires moves (slots.pos.get i) (slots.neg.get j)

theorem physical_wires (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (seen : Exposes moves) (i j : Bool) :
    probe moves r p n i j = some [OpenLocalHistory.expected i j] := by
  have origins := (First.open_first o (First.before_of_history pre first) pair).2
  unfold probe
  rw [origins]
  have hp : First.openOrigins.pos.get i = OpenLocalHistory.positive i := by cases i <;> rfl
  have hn : First.openOrigins.neg.get j = OpenLocalHistory.negative j := by cases j <;> rfl
  change OpenLocalHistory.wires moves (First.openOrigins.pos.get i) (First.openOrigins.neg.get j) = _
  rw [hp, hn]
  exact OpenLocalHistory.wires_eq seen i j

theorem same_wires (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (pre' : Schedule.Steps (RefStep o') k' Trace.openStart r')
    (first' : Trace.NoEarlierFan r') (pair' : ActiveAt nativeSignature r'.net p' n' .dupPos .dupNeg)
    (seen : Exposes moves) (seen' : Exposes moves') (i j : Bool) :
    probe moves r p n i j = probe moves' r' p' n' i j :=
  (physical_wires pre first pair seen i j).trans (physical_wires pre' first' pair' seen' i j).symm

def binding (moves : List Addr) (r : RefState) (p n : Nat) (i j : Bool) : Prop :=
  (probe moves r p n i j).any (fun ws => !ws.isEmpty) = true

theorem requires_comm (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (seen : Exposes moves) (choice : Bool) :
    PreservesBinding (binding moves r p n) choice ↔ choice = false := by
  have full (i j) : binding moves r p n i j := by simp [binding, physical_wires pre first pair seen]
  cases choice
  · simp [PreservesBinding, Patch.supports_comm, full]
  · constructor
    · intro holds
      have off := (holds false true).mpr (full false true)
      contradiction
    · intro h; contradiction

end S8S10.PortOrigin.OpenHistoryMeeting
