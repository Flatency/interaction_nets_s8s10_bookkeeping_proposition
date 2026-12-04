import S8S10.FrontCopySalikhLoop
import S8S10.FrontCopyFanRefinement
import S8S10.UnboundedSchedules

namespace S8S10.PortOrigin.FrontCopyDivergence

open Schedule
open FrontCopyMachine (implementation)
open FrontCopyFanHistory (compareRequests)
open SalikhmetovSource (source closed)

private abbrev initial := start implementation (fun _ => true) source closed

theorem physical_no_halt (pre : Steps (RunStep implementation) m initial h) :
    ¬ Terminal (RunStep implementation) h := by
  apply no_halt_of_unbounded (PhysicalSquare.live_diamond implementation) _ pre
  intro k
  obtain ⟨cs,g,path,length⟩ := FrontCopySalikhLoop.arbitrarily_long k
  obtain ⟨u,_,lift⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) path initial rfl
  exact ⟨cs.length,u,by omega,lift.steps⟩

theorem reference_no_halt (pre : Steps (RefStep compareRequests) m (refInit (fun _ => true) source) r) :
    ¬ Terminal (RefStep compareRequests) r := by
  intro stop
  let sim := FrontCopyFanRefinement.refinement
  obtain ⟨_,path,_⟩ := pre.labels
  obtain ⟨_,_,lift,_,rel⟩ := sim.replayTrace path (sim.initial _ _ closed)
  obtain ⟨_,_,finish,_,_,halt⟩ := sim.finish rel stop
  exact physical_no_halt (lift.append finish).steps halt

theorem physical_all_diverge :
    InfiniteRun (RunStep implementation) initial ∧
      ∀ {out}, MaximalRun (RunStep implementation) initial out → out = none :=
  divergent_maximal physical_no_halt

theorem reference_all_diverge :
    InfiniteRun (RefStep compareRequests) (refInit (fun _ => true) source) ∧
      ∀ {out}, MaximalRun (RefStep compareRequests) (refInit (fun _ => true) source) out → out = none :=
  divergent_maximal reference_no_halt

end S8S10.PortOrigin.FrontCopyDivergence
