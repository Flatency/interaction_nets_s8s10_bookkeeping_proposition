import S8S10.GroupedThreeUseRuns

namespace S8S10.PortOrigin.GroupedThreeUseTerminal

open GroupedThreeUseRuns (RawStep initial afterTwelve sites)
open GroupedRequestMachine (Node)

private def exchange (a b k : Nat) := if k = a then b else if k = b then a else k

private theorem exchange_twice (a b k : Nat) : exchange a b (exchange a b k) = k := by
  unfold exchange
  grind

private def firstId (g : Net Node) := (g.nodes.head?.map Prod.fst).getD 0

/-- Check exact decorated tables after a single transposition of node names.
    The comparison inspects labels and all wires, including disconnected ones. -/
private def sameTerminal (g : Net Node) :=
  decide (g.renameNodes (exchange (firstId g) (firstId afterTwelve)) = afterTwelve)

private def allAtDepth (test : Net Node → Bool) : Nat → Net Node → Bool
  | 0,g => test g
  | k+1,g => (sites g).all fun s => (s.fire g).all fun (_,h) => allAtDepth test k h

private theorem tested (path : Schedule.Steps RawStep k g h) (ok : allAtDepth test k g) : test h := by
  induction path with
  | nil => exact ok
  | cons step _ ih =>
    obtain ⟨_,step⟩ := step
    cases step with
    | @fire s live fired =>
      have checked := List.all_eq_true.mp ok s ((GroupedThreeUseRuns.sites_spec ..).mpr live)
      exact ih (by simpa [fired] using checked)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem all_checked : allAtDepth sameTerminal 12 initial := by decide +kernel

/-- The physical presentation at every depth-twelve leaf agrees exactly
    with the recorded endpoint after exchanging the two surviving node names. -/
theorem twelve_steps (path : Schedule.Steps RawStep 12 initial g) :
    ∃ f : Nat → Nat, (∀ k, f (f k) = k) ∧ g.renameNodes f = afterTwelve :=
  ⟨exchange (firstId g) (firstId afterTwelve),exchange_twice _ _,of_decide_eq_true (tested path all_checked)⟩

/-- Every reachable raw terminal is the same fully decorated graph class. -/
theorem terminal_graph (path : Schedule.Steps RawStep k initial g) (halt : Schedule.Terminal RawStep g) :
    graphOf g = graphOf afterTwelve := by
  obtain ⟨rfl,_⟩ := GroupedThreeUseRuns.terminal_read path halt
  obtain ⟨f,undo,eq⟩ := twelve_steps path
  exact (graphOf_rename g f f undo undo).trans (congrArg graphOf eq)

end S8S10.PortOrigin.GroupedThreeUseTerminal
