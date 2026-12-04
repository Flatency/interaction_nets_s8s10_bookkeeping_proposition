import S8S10.RetainedRoot
import S8S10.PhysicalCosts
import S8S10.TerminalObservation

namespace S8S10.PortOrigin.InterleavedObservations

open InterleavedErasureCollision
open GroupedRequestMachine (Node init machine implementation)

set_option maxRecDepth 100000

/-- The two sides obtain their requests separately: source binders and the
    native history on the reference side, retained records on the physical
    graph. The agreement is for all proposed answers, including wrong ones. -/
theorem terminal_agreement (v : Term) :
    (RetainedRoot.physical (graphOf rowsColored) v ↔ RetainedRoot.reference.denotes rowsEnd v) ∧
    (RetainedRoot.physical (graphOf columnsColored) v ↔ RetainedRoot.reference.denotes columnsEnd v) := by
  have agree {raw : Net Node} {r : RefState} {t : Term}
      (p : RetainedRoot.physical (graphOf raw) t) (q : RetainedRoot.reference.denotes r t) :
      RetainedRoot.physical (graphOf raw) v ↔ RetainedRoot.reference.denotes r v :=
    ⟨fun h => RetainedRoot.physical_unique p h ▸ q, fun h => RetainedRoot.reference.unique q h ▸ p⟩
  obtain ⟨pr,pc,rr,rc⟩ := RetainedRoot.collision_results
  exact ⟨agree (raw := rowsColored) (r := rowsEnd) (t := rowsNF) pr rr,
    agree (raw := columnsColored) (r := columnsEnd) (t := columnsNF) pc rc⟩

/-- A correct reference relation must distinguish the two stopped histories,
    even if the proposed bare relation is partial or nondeterministic. -/
theorem cannot_forget_history (base : ReferenceAdequate meaning o obs)
    (bare : Graph Tag → Term → Prop) :
    ¬ ((∀ v, obs.denotes rowsEnd v ↔ bare (graphOf rowsEnd.net) v) ∧
       (∀ v, obs.denotes columnsEnd v ↔ bare (graphOf columnsEnd.net) v)) := by
  rintro ⟨left,right⟩
  obtain ⟨pr,hr,pc,hc⟩ := reference_runs o
  have seen := (base.terminal_iff_normalFormOf sources.1 pr hr).2 sources.2.2.1
  have same := (left _).mp seen
  rw [bare_iso] at same
  have wrong := (base.terminal_iff_normalFormOf sources.2.1 pc hc).1 ((right _).mpr same)
  exact different_nf (wrong.unique sources.2.2.2)

/-- Every maximal schedule halts after n physical steps with the indicated
    *unique* graph observation. This includes schedules that rearrange the
    physical node allocations used in the explicit witness. -/
def AllSchedules (t v : Term) (n : Nat) (ht : t.Closed) : Prop :=
  ∃ h : Live implementation,
    Schedule.Steps (RunStep implementation) n (start implementation (fun _ => true) t ht) h ∧
    Schedule.Terminal (RunStep implementation) h ∧ (∀ w, RetainedRoot.physical h.val w ↔ w = v) ∧
    ∀ out, Schedule.MaximalRun (RunStep implementation) (start implementation (fun _ => true) t ht) out →
      out = some (n,h)

private theorem all_of_run {raw : Net Node} (ht : t.Closed)
    (run : Schedule.Trace (Fire machine) cs (graphOf (init (fun _ => true) t)) (graphOf raw))
    (stop : Schedule.Terminal (PhysStep machine) (graphOf raw))
    (seen : RetainedRoot.physical (graphOf raw) v) : AllSchedules t v cs.length ht := by
  obtain ⟨h,rep,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation)
    run (start implementation (fun _ => true) t ht) rfl
  have halt : Schedule.Terminal (RunStep implementation) h := by
    rintro u ⟨c,edge⟩
    exact stop u.val ⟨c,rep ▸ (edge : Fire machine h.val c u.val)⟩
  refine ⟨h,path.steps,halt,?_,fun _ => PhysicalSquare.maximal path.steps halt⟩
  rw [rep]
  exact fun _ => ⟨fun hw => RetainedRoot.physical_unique hw seen, fun eq => eq ▸ seen⟩

theorem all_schedules :
    AllSchedules rows rowsNF 19 sources.1 ∧ AllSchedules columns columnsNF 19 sources.2.1 := by
  obtain ⟨⟨_,r,nr,hr⟩,⟨_,c,nc,hc⟩,_⟩ := colored_collision
  obtain ⟨first,second,_⟩ := RetainedRoot.collision_results
  exact ⟨nr ▸ all_of_run sources.1 r hr first, nc ▸ all_of_run sources.2.1 c hc second⟩

end S8S10.PortOrigin.InterleavedObservations
