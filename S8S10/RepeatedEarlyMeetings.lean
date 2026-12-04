import S8S10.RepeatedIdentityPorts
import S8S10.RepeatedIdentityHistory
import S8S10.RepeatedGridPorts
import S8S10.RepeatedGridHistory

namespace S8S10.PortOrigin.RepeatedEarlyMeetings
open RepeatedEveryPrefix (sourceInput)

def identityProbe (moves : List Source.Addr) (r : RefState) (p n : Nat) (i j : Bool) := do
  let pos ← Lineage.atPort sourceInput ⟨r⟩ p i
  let neg ← Lineage.atPort sourceInput ⟨r⟩ n j
  RepeatedIdentityHistory.wires moves pos.request neg.request

theorem identity_wires (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (key : RepeatedRecognition.birthKey r.past p n = some RepeatedIdentityPorts.key)
    (seen : RepeatedIdentityHistory.Exposes moves) (i j : Bool) :
    identityProbe moves r p n i j = some (if i == j then [RepeatedIdentityHistory.expected i] else []) := by
  unfold identityProbe
  rw [(RepeatedIdentityPorts.ports pre key i).1, (RepeatedIdentityPorts.ports pre key j).2]
  cases i <;> cases j <;> apply RepeatedIdentityHistory.source_wires seen

def gridProbe (moves : List Source.Addr) (use : Bool) (r : RefState) (p n : Nat) (i j : Bool) := do
  let pos ← RepeatedGridPorts.positive r p i
  let neg ← RepeatedGridPorts.negative r n j
  RepeatedGridHistory.wires moves use pos neg

theorem grid_wires (hit : RepeatedGridPorts.matchesAt r p n use = true)
    (seen : RepeatedBinderHistory.Exposes moves) (i j : Bool) :
    gridProbe moves use r p n i j = some (if i == j then [RepeatedBinderHistory.expected j use] else []) := by
  unfold gridProbe
  rw [(RepeatedGridPorts.marks hit i).1,(RepeatedGridPorts.marks hit j).2]
  exact RepeatedGridHistory.source_wires seen use i j

/-- The two native patches can be distinguished by their support on an
    off-diagonal entry, once all four lexical observations are known. -/
theorem diagonal {q : Bool → Bool → Option (List α)} {w : Bool → Bool → α}
    (cells : ∀ i j, q i j = some (if i == j then [w i j] else [])) :
    (∀ i j, (q i j).isSome = true) ∧
    (∀ c, PreservesBinding (BindingChoice.binding q) c ↔ c = true) := by
  have diag (i j) : BindingChoice.binding q i j ↔ i = j := by
    unfold BindingChoice.binding
    rw [cells]
    cases i <;> cases j <;> simp
  refine ⟨fun i j => by rw [cells]; rfl, fun c => ?_⟩
  cases c
  · constructor
    · intro fits
      exact (diag false true).mp ((fits false true).mp (by decide))
    · intro h; contradiction
  · simp [PreservesBinding, Patch.supports_ann, diag]

end S8S10.PortOrigin.RepeatedEarlyMeetings
