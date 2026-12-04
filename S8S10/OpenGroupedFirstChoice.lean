import S8S10.GroupedCompletedExamples
import S8S10.OpenFirstTerminalTransport
import S8S10.ResidualRequestReadback

namespace S8S10.PortOrigin.OpenGroupedFirstChoice

open ResidualRequests (compareRequests)
open GroupedRequestMachine (implementation)

private theorem closed : Source.openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

/-- Two independent certificates distinguish the physical rules at every
    first exposure. An ANN at that cut would give a 32-step maximal run.
    All complete native runs of the grouped candidate have 34 steps. -/
theorem candidate_comm (pre : Schedule.Steps (RefStep o) n Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : HistoryOracle.LiveFan r p q) :
    compareRequests r p q = false := by
  cases bit : compareRequests r p q with
  | false => rfl
  | true =>
    obtain ⟨hs,t,continuation,_,_,_,count⟩ := OpenFirstTerminalTransport.first_choice pre first pair
    have actual := OpenFirstTerminalTransport.before_replay (First.before_of_history pre first) compareRequests
    obtain ⟨ps,prior,len⟩ := actual.labels
    obtain ⟨suffix,halt⟩ := continuation compareRequests
    have bad := prior.append (.cons (OpenFirstTerminalTransport.fire_ann pair bit) suffix)
    obtain ⟨_,cs,physical,len34,_,stop,_⟩ := GroupedCompletedExamples.open_copy.physical
    obtain ⟨last,rep,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) physical
      (S8S10.start implementation Source.openPlace Source.openSource closed) rfl
    have terminal : Schedule.Terminal (RunStep implementation) last := by
      rintro next ⟨c,move⟩
      exact stop next.val ⟨c,rep ▸ move⟩
    obtain ⟨_,equal,_⟩ := ResidualRequestReadback.maximal_of_physical closed path terminal
      (.finite bad.steps halt)
    have lengths := congrArg Prod.fst (Option.some.inj equal)
    simp only [List.length_append,List.length_cons] at lengths
    omega

end S8S10.PortOrigin.OpenGroupedFirstChoice
