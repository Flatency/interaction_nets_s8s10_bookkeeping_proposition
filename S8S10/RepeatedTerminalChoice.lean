import S8S10.ReferenceCertificateExamples
import S8S10.ReferenceSchedule
import S8S10.RepeatedBinderMeeting

namespace S8S10.PortOrigin.RepeatedTerminalChoice

open RepeatedTrace (initial canonical)
open HistoryOracle.RepeatedFullRuns (normalForm)

/-- Alter the bit only at the selected occurrence. The proofs start at a
    common eight-frame history and take the very same active pair next. -/
private def chooseBit (bit : Bool) : Oracle := fun r p n =>
  if r.past.length = 8 ∧ p = 28 ∧ n = 15 then bit else true

def after (bit : Bool) : RefState :=
  ⟨contract nativeSignature canonical.net 28 15 .dupPos .dupNeg
    ((nativeRhs bit .dupPos .dupNeg).getD default),
   ⟨canonical.net,28,15,actionOf .dupPos .dupNeg bit⟩ :: canonical.past⟩

private theorem branch (bit : Bool) : RefStep (chooseBit bit) canonical (after bit) := by
  have hit : chooseBit bit canonical 28 15 = bit := if_pos ⟨rfl,rfl,rfl⟩
  have patch : nativeRhs (chooseBit bit canonical 28 15) .dupPos .dupNeg =
      some ((nativeRhs bit .dupPos .dupNeg).getD default) := by rw [hit]; cases bit <;> rfl
  have step := RefFire.fire (oracle := chooseBit bit) RepeatedTrace.simultaneous_meetings.1 patch
  exact ⟨_,by simpa [frameOf,after,hit] using step⟩

private def remaining (bit : Bool) := if bit then 28 else 30
private def result (bit : Bool) := ReferenceSchedule.run (chooseBit bit) (remaining bit) (after bit)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem certified (bit : Bool) :
    ((result bit).bind (fun r => ReferenceCertificate.check r ReferenceCertificateExamples.repeatedMoves)) =
      some normalForm := by cases bit <;> decide +kernel

/-- Either local wiring admits a complete execution with exactly the source
    NF as root readback. At this same site only COMM preserves the four-port
    binding of the exposed source history. -/
theorem same_root_distinct_bindings (bit : Bool) :
    (∃ r, Schedule.Steps (RefStep (chooseBit bit)) 8 initial canonical ∧
      RefStep (chooseBit bit) canonical (after bit) ∧
      Schedule.Steps (RefStep (chooseBit bit)) (if bit then 28 else 30) (after bit) r ∧
      Schedule.Terminal (RefStep (chooseBit bit)) r ∧ ReadsRoot r.net normalForm ∧
      RepeatedSource.source.NormalFormOf normalForm) ∧
    (∀ {moves}, RepeatedBinderHistory.Exposes moves →
      (PreservesBinding (BindingChoice.binding (RepeatedBinderMeeting.probe moves canonical 28 15)) bit ↔
        bit = false)) := by
  obtain ⟨r,hit,cert⟩ := Option.bind_eq_some_iff.mp (certified bit)
  have pre := RepeatedTrace.canonical_reachable (chooseBit bit)
  have edge := branch bit
  have tail := ReferenceSchedule.legal hit
  obtain ⟨xs,left,_⟩ := (pre.snoc edge).labels
  obtain ⟨ys,right,_⟩ := tail.labels
  have run := (left.append right).steps
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  have accepted := (ReferenceCertificate.exists_check_iff (A := RepeatedTrace.placement) closed run).mp ⟨_,cert⟩
  exact ⟨⟨r,pre,edge,tail,accepted⟩,fun seen =>
    RepeatedBinderMeeting.requires_comm RepeatedBinderPorts.original_hits.1 seen bit⟩

end S8S10.PortOrigin.RepeatedTerminalChoice
