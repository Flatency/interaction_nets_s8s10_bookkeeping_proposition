import S8S10.PortHistoryTrace
import S8S10.PortHistoryExposure

namespace S8S10.PortOrigin.PortHistoryTraceExample

open PortHistoryExposure
open PortHistoryTrace (Supported viaGraph)
open ProducerBindingTransport (key)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires)
open TraceSourceJoin (contacts)
open Schedule (Trace)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private def wrong (c : SourceHistoryJoin.Contact) := !c.answer && (key c.state c.positive c.negative == some firstName)

private theorem checked : (contacts [] stop.past.reverse).any wrong = true := by decide +kernel

/-- An actual native prefix that has already committed a fan crossing
    rejected by source binding. The lack of a choice at its later fan
    is not what rules out this prefix. -/
theorem rejected : ¬ Trace (Fires (reader viaGraph) program) stop.past.reverse seed stop := by
  intro ref_
  have all_ := (PortHistoryTrace.graph_trace_iff closed (native 49)).mp ref_
  obtain ⟨c,mem,ok⟩ := List.any_eq_true.mp checked
  change (!c.answer && (key c.state c.positive c.negative == some firstName)) = true at ok
  obtain ⟨off,found⟩ := Bool.and_eq_true_iff.mp ok
  have flag : c.answer = false := by simpa using off
  have id_ : key c.state c.positive c.negative = some firstName := beq_iff_eq.mp found
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil (native 49) c mem
  obtain ⟨k,atK,wire⟩ := all_ c mem
  have e : k = firstName := Option.some.inj (atK.symm.trans id_)
  rw [e,flag,RefState.initialNet_of_steps pre] at wire
  have wrong := (first_choice false).mp (PortHistoryMeaning.admits_iff.mp wire)
  contradiction

/-- A different run of the same compiled input, with all fourteen fan
    choices supported, including the four positive fans of depth two. -/
theorem accepted : Trace (Fires (reader viaGraph) program) Admitted.frames seed Admitted.lastState ∧
    ∀ c ∈ contacts [] Admitted.frames, Supported program c.state c.positive c.negative c.answer := by
  have pre := Admitted.certificate.paths.2
  exact ⟨PortHistoryTrace.graph_fires closed ▸ pre,(PortHistoryTrace.trace_iff Admitted.native).mp pre⟩

end S8S10.PortOrigin.PortHistoryTraceExample
