import S8S10.RepeatedEveryPrefix
import S8S10.RepeatedOrigin
import S8S10.LineagePortAnswer

namespace S8S10.PortOrigin.RepeatedEveryPrefix

open RepeatedMeetings (input expected)
open RepeatedSource (variablePath binderPath)
open RepeatedRecognition (Exposes)

/-- Matching the source call identifies all four auxiliary port observations
    across two independent prefixes, including their ordered copy histories. -/
theorem same_ports
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (seen : Exposes r p n i)
    (pre' : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r') (seen' : Exposes r' p' n' i)
    (b : Bool) :
    Lineage.atPort input ⟨r⟩ p b = Lineage.atPort input ⟨r'⟩ p' b ∧
    Lineage.atPort input ⟨r⟩ n b = Lineage.atPort input ⟨r'⟩ n' b := by
  obtain ⟨hp, hn⟩ := ports pre seen b
  obtain ⟨hp', hn'⟩ := ports pre' seen' b
  exact ⟨hp.trans hp'.symm, hn.trans hn'.symm⟩

theorem sameMeeting_ports
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pre' : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r')
    (same : RepeatedRecognition.SameMeeting r p n r' p' n') (b : Bool) :
    Lineage.atPort input ⟨r⟩ p b = Lineage.atPort input ⟨r'⟩ p' b ∧
    Lineage.atPort input ⟨r⟩ n b = Lineage.atPort input ⟨r'⟩ n' b := by
  obtain ⟨_, first, second⟩ := same
  exact same_ports pre first pre' second b

/-- Probe a binder port in one prefix against a body port in another. Both
    source addresses are recovered exactly when the call and branch agree. -/
theorem lexical_wires
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (seen : Exposes r p n i)
    (pre' : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r') (seen' : Exposes r' p' n' i')
    (j l : Bool) :
    RepeatedOrigin.newWires (Lineage.atPort input ⟨r⟩ p j) (Lineage.atPort input ⟨r'⟩ n' l) =
      some (if i == i' && j == l then [(variablePath i' l, binderPath i j)] else []) := by
  rw [(ports pre seen j).1, (ports pre' seen' l).2]
  simpa only [RepeatedOrigin.positive, RepeatedOrigin.negative,
    (RepeatedMeetings.ports false i j).1, (RepeatedMeetings.ports false i' l).2]
    using RepeatedOrigin.port_bindings false i j i' l

/-- Read the support of the lexical wires from the four physical ports in
    the current state, before choosing either native patch. -/
def binding (r : RefState) (p n : Nat) (j l : Bool) : Prop :=
  (RepeatedOrigin.newWires (Lineage.atPort input ⟨r⟩ p j) (Lineage.atPort input ⟨r⟩ n l)).any
    (fun ws => !ws.isEmpty) = true

theorem requires_ann
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (seen : Exposes r p n i)
    (choice : Bool) : PreservesBinding (binding r p n) choice ↔ choice = true := by
  have same : binding r p n = RepeatedOrigin.binding false i := by
    funext j l
    unfold binding RepeatedOrigin.binding RepeatedOrigin.positive RepeatedOrigin.negative
    rw [(ports pre seen j).1, (ports pre seen l).2,
      (RepeatedMeetings.ports false i j).1, (RepeatedMeetings.ports false i l).2]
  rw [same]
  exact (RepeatedOrigin.encounter false i choice).2

/-- The history decoder returns the patch independently singled out by the
    lexical witnesses at this exposed meeting. -/
theorem answer_ann
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (seen : Exposes r p n i) :
    Lineage.answer input r p n = some true := by
  have same := Lineage.answer_eq_of_ports (I := input)
    (r := r) (u := (RepeatedMeetings.endpoint false).ref)
    (p := p) (n := n) (p' := RepeatedMeetings.pos false i) (n' := RepeatedMeetings.neg false i)
    (positive := expected .binder i) (negative := expected .body i)
    (ports pre seen) (RepeatedMeetings.ports false i)
  exact same.trans ((RepeatedOrigin.answer_iff_binding false i true).mpr
    ((RepeatedOrigin.encounter false i true).2.mpr rfl))

end S8S10.PortOrigin.RepeatedEveryPrefix
