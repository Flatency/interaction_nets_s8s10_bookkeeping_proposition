import S8S10.RepeatedRecognition
import S8S10.RepeatedInterleavings

namespace S8S10.PortOrigin.RepeatedRecognition

/-- The original two traces allocate the calls' fans in opposite orders.
    Only the two outputs of one spread share a birth key. -/
theorem original_birth_key (alternate i k : Bool) :
    birthKey (RepeatedMeetings.endpoint alternate).ref.past
      (RepeatedMeetings.pos alternate i) (RepeatedMeetings.neg alternate k) =
      (if i = k then some (callKey i) else none) := by
  cases alternate <;> cases i <;> cases k <;> decide +kernel

theorem original_exposes (alternate call : Bool) :
    Exposes (RepeatedMeetings.endpoint alternate).ref
      (RepeatedMeetings.pos alternate call) (RepeatedMeetings.neg alternate call) call := by
  exact ⟨RepeatedMeetings.active alternate call, by simpa using original_birth_key alternate call call⟩

open RepeatedInterleavings (PrefixOrder orders)

private def checkPairs (order : PrefixOrder) (w : List Bool) : Bool :=
  let past := (RepeatedInterleavings.endpoint order w).ref.past
  [false, true].all fun i => [false, true].all fun k =>
    birthKey past (RepeatedInterleavings.pos order w i) (RepeatedInterleavings.neg order w k) ==
      (if i = k then some (callKey i) else none)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certificate (order : PrefixOrder) : orders.all (checkPairs order) = true := by
  obtain ⟨calls, copies⟩ := order
  cases calls <;> cases copies <;> decide +kernel

/-- Probe every positive/negative combination at every endpoint. A mixed
    pair has no common birth, even though each fan belongs to a live meeting. -/
theorem shuffle_birth_key (order : PrefixOrder) (w : List Bool) (hw : w ∈ orders) (i k : Bool) :
    birthKey (RepeatedInterleavings.endpoint order w).ref.past
      (RepeatedInterleavings.pos order w i) (RepeatedInterleavings.neg order w k) =
      (if i = k then some (callKey i) else none) := by
  have h := List.all_eq_true.mp (certificate order) w hw
  unfold checkPairs at h
  have hi : i ∈ [false, true] := by cases i <;> decide
  have hk : k ∈ [false, true] := by cases k <;> decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i hi) k hk)

/-- On each of the eighty schedules, a physically active pair is recognized
    under exactly its own call index. -/
theorem shuffle_exposes_iff (order : PrefixOrder) (w : List Bool) (hw : w ∈ orders)
    (i k call : Bool) :
    Exposes (RepeatedInterleavings.endpoint order w).ref
      (RepeatedInterleavings.pos order w i) (RepeatedInterleavings.neg order w k) call ↔
      i = k ∧ i = call := by
  obtain ⟨len, count⟩ := (RepeatedInterleavings.mem_orders w).mp hw
  have active := ((RepeatedInterleavings.all_orders order w len count).2 i).1
  unfold Exposes
  rw [shuffle_birth_key order w hw i k]
  by_cases hs : i = k
  · subst k
    simp only [active, true_and]
    cases i <;> cases call <;> decide
  · simp [hs]

private def earlyMoves := (RepeatedMeetings.script false).take 20

private theorem early_ok : (Lineage.replay RepeatedMeetings.input earlyMoves).isSome = true := by
  decide +kernel

def early : Lineage.State := (Lineage.replay RepeatedMeetings.input earlyMoves).get early_ok

/-- Immediately after copying the right call's I, its pair is active while
    no pair of live cells exposes the left call. This is three steps before
    the canonical simultaneous checkpoint. -/
theorem early_witness :
    Schedule.Steps (Lineage.Justified RepeatedMeetings.input) 20 RepeatedTrace.initial early.ref ∧
    Exposes early.ref 57 58 true ∧ ∀ p n, ¬ Exposes early.ref p n false := by
  have replayed : Lineage.replay RepeatedMeetings.input earlyMoves = some early :=
    (Option.some_get early_ok).symm
  have active : ActiveAt nativeSignature early.ref.net 57 58 .dupPos .dupNeg := by
    unfold ActiveAt Net.HasWire
    decide +kernel
  have absent : ∀ p ∈ early.ref.net.nodes, ∀ n ∈ early.ref.net.nodes,
      p.2 = .dupPos → n.2 = .dupNeg → birthKey early.ref.past p.1 n.1 ≠ some (callKey false) := by
    decide +kernel
  refine ⟨Lineage.replay_justified replayed, ⟨active, by decide +kernel⟩, ?_⟩
  intro p n h
  exact absent (p, .dupPos) h.1.2.1 (n, .dupNeg) h.1.2.2.1 rfl rfl h.2

end S8S10.PortOrigin.RepeatedRecognition
