import S8S10.LocalRequestSimulation
import S8S10.OpenLocalDecision
import S8S10.RepeatedLocalDecisions
import S8S10.RepeatedFullRuns
import S8S10.Problem

namespace S8S10.PortOrigin.LocalExampleRuns

open LocalRequestSimulation (shadow simulate)
open LocalRequestMachine (machine)
open HistoryOracle (VerifiedStep VerifiedFire)
open RepeatedEveryPrefix (sourceInput)

def charge (f : Frame) : Charge := ⟨some f.action, 0⟩

abbrev physical (I : Lineage.Input) (r : RefState) := graphOf (shadow I r)

/-- Each certified step on this input has a realization with the same commit.
    The reconstruction of records is used solely to relate the two machines. -/
theorem repeated_fire (pre : Schedule.Steps VerifiedStep k RepeatedTrace.initial r)
    (edge : VerifiedFire r f u) :
    Fire machine (physical sourceInput r) (charge f) (physical sourceInput u) := by
  have reachable := HistoryOracle.replay_verified pre (fun _ _ _ => false)
  obtain ⟨⟨_,fire⟩,justified⟩ := edge
  apply simulate (Lineage.supported_reachable reachable) fire
  intro c bit
  exact RepeatedLocalDecisions.choose_of_query reachable (justified c bit)

private theorem past_after (h : RefFire o r f u) : u.past = f :: r.past := by cases h; rfl

private theorem lift_tail (path : Schedule.Steps VerifiedStep m r u)
    (pre : Schedule.Steps VerifiedStep k RepeatedTrace.initial r) :
    ∃ fs : List Frame, fs.length = m ∧ u.past = fs.reverse ++ r.past ∧
      Schedule.Trace (Fire machine) (fs.map charge) (physical sourceInput r) (physical sourceInput u) := by
  induction path generalizing k with
  | nil => exact ⟨[], rfl, rfl, .nil⟩
  | cons step _ ih =>
    obtain ⟨f, edge⟩ := step
    obtain ⟨fs,len,past,tail⟩ := ih (pre.snoc ⟨f,edge⟩)
    rw [past_after edge.1.choose_spec] at past
    exact ⟨f :: fs, by simp [len], by simpa using past, .cons (repeated_fire pre edge) tail⟩

/-- The whole physical charge log is fixed by the actual verified frames,
    even for a prefix ending in the middle of evaluation. -/
theorem repeated_prefix (path : Schedule.Steps VerifiedStep k RepeatedTrace.initial r) :
    Schedule.Trace (Fire machine) (r.past.reverse.map charge)
      (graphOf (LocalRequestMachine.init sourceInput)) (physical sourceInput r) ∧
    r.past.length = k := by
  obtain ⟨fs,len,h,trace⟩ := lift_tail path .nil
  change r.past = fs.reverse ++ [] at h
  simp only [List.append_nil] at h
  rw [h, List.reverse_reverse, List.length_reverse]
  exact ⟨trace,len⟩

private theorem join (first : Schedule.Steps R n a b) (last : Schedule.Steps R m b c) :
    Schedule.Steps R (n+m) a c := by
  induction first with
  | nil => simpa using last
  | cons edge _ ih => simpa [Nat.succ_add] using Schedule.Steps.cons edge (ih last)

open HistoryOracle.RepeatedFullRuns (normalForm Final)
open RepeatedInterleavings (PrefixOrder script orders)

/-- Physical cost includes all contractions, including ones away from the root.
    The witness keeps the requested 23-address prefix connected to this endpoint. -/
theorem repeated_schedules (order : PrefixOrder) (w : List Bool) (hw : w ∈ orders) :
    ∃ meeting r,
      Schedule.Trace HistoryOracle.VerifiedReplay.AtAddress (script order w) RepeatedTrace.initial meeting ∧
      Schedule.Steps VerifiedStep 16 meeting r ∧ Final r ∧
      Schedule.Trace (Fire machine) (r.past.reverse.map charge)
        (graphOf (LocalRequestMachine.init sourceInput)) (physical sourceInput r) ∧
      Schedule.Terminal (PhysStep machine) (physical sourceInput r) ∧
      readsDecorated (physical sourceInput r) normalForm ∧
      Cost.work (managerCount (LocalRequestMachine.init sourceInput)) (r.past.reverse.map charge) = 39 := by
  obtain ⟨meeting,left,both,r,path,len,⟨f,hf,_⟩,⟨g,hg,_⟩,rest,done⟩ :=
    (HistoryOracle.RepeatedFullRuns.all_orders order w hw).path
  have tail : Schedule.Steps VerifiedStep 16 meeting r := .cons ⟨f,hf⟩ (.cons ⟨g,hg⟩ rest)
  have first := HistoryOracle.VerifiedReplay.trace_steps path
  rw [len] at first
  obtain ⟨physicalPath,count⟩ := repeated_prefix (join first tail)
  refine ⟨meeting,r,path,tail,done,physicalPath,
    PassiveGraph.terminal_of_passive machine _ done.passive_wires,
    ⟨shadow sourceInput r,r.net,rfl,.core (fun id _ => (Lineage.history sourceInput r.past).lookup id),
      done.2.1⟩,?_⟩
  rw [zeroManager_trace_cost _ physicalPath, List.length_map, List.length_reverse, count]

private theorem ordinary_prefix (path : Schedule.Steps (First.Before o) k r u)
    (supported : Lineage.Supported OpenLocalDecision.input r) :
    Schedule.Steps (PhysStep machine) k (physical OpenLocalDecision.input r)
      (physical OpenLocalDecision.input u) := by
  induction path with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨noFan, f, fire⟩ := step
    refine .cons ⟨charge f, simulate supported fire ?_⟩ (ih (Lineage.supported_step supported fire))
    intro c bit
    cases fire with
    | @fire p n a b rhs active _ =>
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        exact False.elim (noFan p n active)
      · simp [frameOf,actionOf,fan] at bit

/-- On the open input any first exposure admits the same local COMM. -/
theorem open_comm (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) :
    Schedule.Steps (PhysStep machine) k (graphOf (LocalRequestMachine.init OpenLocalDecision.input))
      (physical OpenLocalDecision.input r) ∧
    ∃ f u, VerifiedFire r f u ∧ (f.positiveId, f.negativeId) = (p,n) ∧
      f.action.pairing = some false ∧
      Fire machine (physical OpenLocalDecision.input r) (charge f) (physical OpenLocalDecision.input u) := by
  obtain ⟨f,u,checked,hp,hn,bit,_⟩ := HistoryOracle.open_prefix_comm pre first live
  refine ⟨ordinary_prefix (First.before_of_history pre first) (Lineage.supported_initial _),
    f,u,checked,Prod.ext hp hn,bit,simulate (Lineage.supported_reachable pre) checked.1.choose_spec ?_⟩
  intro c hc
  have hit := checked.2 c hc
  rw [hp, hn] at hit ⊢
  exact (OpenLocalDecision.agrees pre first live).trans hit

end S8S10.PortOrigin.LocalExampleRuns
