import S8S10.GroupedRegression

namespace S8S10.PortOrigin.GroupedCompletedExamples

open GroupedRequestMachine (Node machine init erase)
open GroupedThreeUseRuns (sites replay)

/-- Choose the first dispatchable physical site in the wire list. The script
    is then replayed with active-site validation. -/
private def script : Nat → Net Node → List (Nat × Nat)
  | 0,_ => []
  | k+1,g =>
    match (sites g).findSome? (fun s => (s.fire g).map (fun e => (s.i,s.j,e.2))) with
    | none => []
    | some (i,j,u) => (i,j)::script k u

private def checked (n : Nat) (g : Net Node) (nf : Term) : Bool :=
  match replay g (script n g) with
  | none => false
  | some (cs,u) => cs.length == n && u.wires.all PassiveGraph.passive &&
    decide (u.nodes.map Prod.fst).Nodup &&
    Readback.readAt (erase u) ((erase u).nodes.length + 4) [] (.pin 0) == some nf

structure Complete (A : Placement) (source nf : Term) (n : Nat) : Prop where
  sourceNF : source.NormalFormOf nf
  physical : ∃ u cs, Schedule.Trace (Fire machine) cs (graphOf (init A source)) (graphOf u) ∧
    cs.length = n ∧ Cost.work (managerCount (init A source)) cs = n ∧
    Schedule.Terminal (PhysStep machine) (graphOf u) ∧ readsDecorated (graphOf u) nf

private theorem of_checked (src : t.NormalFormOf nf) (done : checked n (init A t) nf) : Complete A t nf n := by
  unfold checked at done
  cases hit : replay (init A t) (script n (init A t)) with
  | none => simp [hit] at done
  | some v =>
    obtain ⟨cs,u⟩ := v
    simp only [hit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at done
    obtain ⟨⟨⟨len,passive⟩,unique⟩,reads⟩ := done
    have run := GroupedThreeUseRuns.trace_physical (GroupedThreeUseRuns.replay_trace hit).1
    exact ⟨src,u,cs,run,len,(zeroManager_trace_cost _ run).trans len,
      PassiveGraph.terminal_of_passive machine _ passive,
      ⟨u,erase u,rfl,GroupedRequestMachine.core_erase unique,_,reads⟩⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem repeated :
    Complete RepeatedTrace.placement RepeatedSource.source HistoryOracle.RepeatedFullRuns.normalForm 39 :=
  of_checked HistoryOracle.RepeatedFullRuns.source_normal (by decide +kernel)

def openNormal : Term := .lam (.app (.var 0) (.lam (.var 0)))

theorem open_copy : Complete Source.openPlace Source.openSource openNormal 34 :=
  of_checked (Term.normalizeFor_sound (fuel := 35) (by decide +kernel)) (by decide +kernel)

end S8S10.PortOrigin.GroupedCompletedExamples
