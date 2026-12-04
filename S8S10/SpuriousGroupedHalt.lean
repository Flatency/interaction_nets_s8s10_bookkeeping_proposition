import S8S10.BadGroupedTerminal
import S8S10.SalikhmetovSource

namespace S8S10.PortOrigin.SpuriousGroupedHalt

open GroupedRequestMachine (Node init erase implementation machine)
open GroupedThreeUseRuns (replay replay_trace)
open Schedule (Trace Terminal MaximalRun)
open SalikhmetovSource (source closed)

/-- A spurious physical halt contradicts the public specification with
    *any* physical observer, including observers that inspect the whole graph. -/
theorem not_meets_of_no_nf {B : Implementation R M} {read : Observer R M} (ht : t.Closed) (noNF : ∀ v, ¬ t.NormalFormOf v)
    (run : Trace (Fire B.toMachine) cs (graphOf (B.initial A t)) g) (stop : Terminal (PhysStep B.toMachine) g) :
    ¬ MeetsSpec meaning o B I read F obs := by
  rintro ⟨base,_,sim,_,_⟩
  obtain ⟨h,eq,path⟩ := GroupedChurchCounterexample.lift_trace (B := B) run (start B A t ht) rfl
  have halt : Terminal (RunStep B) h := by
    rintro next ⟨c,step⟩
    exact stop next.val ⟨c,eq ▸ (step : Fire B.toMachine h.val c next.val)⟩
  obtain ⟨⟨v,seen⟩,sound⟩ := completed_sound base sim ht path halt
  exact noNF v (sound v seen)

def eager : Placement := fun _ => true
private def script : List (Nat × Nat) := [(2,1),(5,4),(12,3),(7,6),(10,9),(16,8),(18,11),
  (23,19),(14,22),(13,23),(29,24),(17,20),(25,21),(34,15),(26,33),(27,31),(28,32)]

private def result := replay (init eager source) script
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem succeeds : result.isSome := by decide +kernel
def charges := (result.get succeeds).1
def stopped := (result.get succeeds).2

theorem physical : Trace (Fire machine) charges (graphOf (init eager source)) (graphOf stopped) :=
  GroupedReferenceProjection.trace_physical (replay_trace (Option.some_get succeeds).symm).1

theorem count : charges.length = 17 ∧
    charges.filterMap (fun c => c.commit.bind Action.pairing) = [true,false,true,true,true] := by
  decide +kernel

/-- The remaining negative fan loops back to its own principal, and the
    root demand faces its other auxiliary port. There is no active pair. -/
theorem output :
    (erase stopped).nodes = [(0,.nfrcNeg),(30,.dupNeg)] ∧ stopped.wires =
      [(.port 30 2,.port 30 0),(.port 30 1,.port 0 0),(.pin 0,.port 0 1)] := by decide +kernel

theorem terminal : Terminal (PhysStep machine) (graphOf stopped) :=
  PassiveGraph.terminal_of_passive machine _ (by decide +kernel)

theorem every_schedule (run : MaximalRun (RunStep implementation) (start implementation eager source closed) out) :
    ∃ h, out = some (17,h) ∧ h.val = graphOf stopped := by
  obtain ⟨h,eq,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) physical
    (start implementation eager source closed) rfl
  have halt : Terminal (RunStep implementation) h := by
    rintro next ⟨c,step⟩
    exact terminal next.val ⟨c,eq ▸ (step : Fire machine h.val c next.val)⟩
  exact ⟨h,by simpa only [count.1] using PhysicalSquare.maximal path.steps halt run,eq⟩

theorem no_observer_can_repair {read : Observer GroupedRequestMachine.Record Empty} :
    ¬ MeetsSpec meaning o implementation I read F obs :=
  not_meets_of_no_nf closed SalikhmetovSource.no_nf physical terminal

theorem not_adequate : ¬ ReferenceAdequate meaning ResidualRequests.compareRequests
    ResidualRequestReadback.observation :=
  fun base => no_observer_can_repair ((ResidualRequestReadback.meets_iff_adequate _).mpr base)

end S8S10.PortOrigin.SpuriousGroupedHalt
