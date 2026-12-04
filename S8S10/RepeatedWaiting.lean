import S8S10.RepeatedInterleavings
import S8S10.RepeatedOrigin
import S8S10.LineageWaiting
import S8S10.LineagePortAnswer

namespace S8S10.PortOrigin.RepeatedInterleavings
open RepeatedMeetings (input expected)
open RepeatedSource (binderPath variablePath)

/-- Observe the actual lexical wires, including probes between the two
    different calls, for every legal shuffle in this family. -/
theorem lexical_wires (order : PrefixOrder) (w : List Bool)
    (length : w.length = 6) (right : w.count true = 3) (i j k l : Bool) :
    RepeatedOrigin.newWires
      (Lineage.atPort input (endpoint order w) (pos order w i) j)
      (Lineage.atPort input (endpoint order w) (neg order w k) l) =
      some (if i == k && j == l then [(variablePath k l, binderPath i j)] else []) := by
  have hw := (mem_orders w).2 ⟨length, right⟩
  have base := RepeatedOrigin.port_bindings false i j k l
  simpa only [RepeatedOrigin.positive, RepeatedOrigin.negative,
    (RepeatedMeetings.ports false i j).1, (RepeatedMeetings.ports false k l).2,
    (ports order w hw i j).1, (ports order w hw k l).2] using base

/-- From any of the verified prefixes, the scheduler may postpone the given
    call's meeting any finite number of times. The other call may already
    have fired. Binding is read from the surviving target ports themselves. -/
theorem delayed_meeting (order : PrefixOrder) (w : List Bool)
    (length : w.length = 6) (right : w.count true = 3) (i : Bool)
    (delay : Schedule.Steps (Lineage.OtherStep o (pos order w i) (neg order w i))
      d (endpoint order w).ref u) :
    ActiveAt nativeSignature u.net (pos order w i) (neg order w i) .dupPos .dupNeg ∧
    Lineage.answer input u (pos order w i) (neg order w i) = some true ∧
    ∀ j l, RepeatedOrigin.newWires (Lineage.atPort input ⟨u⟩ (pos order w i) j)
      (Lineage.atPort input ⟨u⟩ (neg order w i) l) =
        some (if j == l then [(variablePath i l, binderPath i j)] else []) := by
  have obs := (all_orders order w length right).2 i
  obtain ⟨active, ans, kept⟩ := Lineage.waiting (I := input) delay obs.1
  have sameAnswer := Lineage.answer_eq_of_ports (I := input)
    (r := (endpoint order w).ref) (u := (RepeatedMeetings.endpoint false).ref)
    (p := pos order w i) (n := neg order w i)
    (p' := RepeatedMeetings.pos false i) (n' := RepeatedMeetings.neg false i)
    (positive := expected .binder i) (negative := expected .body i)
    (ports order w ((mem_orders w).2 ⟨length, right⟩) i) (RepeatedMeetings.ports false i)
  have baseline := (RepeatedOrigin.answer_iff_binding false i true).mpr
    ((RepeatedOrigin.encounter false i true).2.mpr rfl)
  refine ⟨active, ans.trans (sameAnswer.trans baseline), fun j l => ?_⟩
  rw [(kept j).1, (kept l).2]
  simpa using lexical_wires order w length right i j i l

end S8S10.PortOrigin.RepeatedInterleavings
