import S8S10.FrontCopyMachine
import S8S10.MixedOpenSourceWires
import S8S10.SecondMeetingBinding

namespace S8S10.PortOrigin.FrontCopyExamples

open GroupedRequestMachine (Node init erase)
open FrontCopyMachine (machine implementation replay replay_trace fireAt)
open Schedule (Trace Terminal MaximalRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Mixed
open MixedGroupedCounterexample (source placement closed nf)

/-- Supply only pairs of principals. The new local rule chooses each patch. -/
def script := MixedGroupedCounterexample.script.take 48 ++
  [(107,86),(106,89),(96,105),(115,109),(114,112),(99,104),(118,108),(117,111)]
private def input := init placement source
private def prefixResult := replay input (script.take 47)
private theorem prefixOK : prefixResult.isSome := by decide +kernel
def meeting := (prefixResult.get prefixOK).2

theorem before_meeting :
    ∃ cs, Trace (Fire machine) cs (graphOf input) (graphOf meeting) ∧ cs.length = 47 :=
  ⟨_,replay_trace (g := input) (xs := script.take 47) (Option.some_get prefixOK).symm⟩

/-- The same bare meeting now has two defined, unequal request keys. -/
theorem meeting_keys :
    erase meeting = erase MixedLateBinding.meeting ∧
    (GroupedStackOrder.keyAt meeting 93).isSome ∧ (GroupedStackOrder.keyAt meeting 82).isSome ∧
      GroupedStackOrder.keyAt meeting 93 ≠ GroupedStackOrder.keyAt meeting 82 := by decide +kernel

theorem chooses_comm :
    (fireAt meeting 93 82).any (fun (c,_) => c.commit == some (actionOf .dupPos .dupNeg false)) = true := by
  decide +kernel

theorem matches_source (leftFirst : Bool) :
    (fireAt meeting 93 82).bind (fun (c,_) => c.commit.bind Action.pairing) =
      BindingChoice.select (MixedOpenSourceWires.probe (MixedCopyCoordinates.tree leftFirst)) := by
  rw [MixedOpenSourceWires.select_comm]
  obtain ⟨⟨c,h⟩,run,selected⟩ := (Option.any_eq_true _ _).mp chooses_comm
  simp [run,beq_iff_eq.mp selected,actionOf]

private def result := replay input script
private theorem success : result.isSome := by decide +kernel
def charges := (result.get success).1
def stopped := (result.get success).2

theorem physical : Trace (Fire machine) charges (graphOf input) (graphOf stopped) :=
  (replay_trace (g := input) (xs := script) (Option.some_get success).symm).1

theorem events : charges.length = 56 ∧ charges.filterMap (fun c => c.commit.bind Action.pairing) =
    [true,true,true,false,true,true,false,false] :=
  ⟨(replay_trace (g := input) (xs := script) (Option.some_get success).symm).2,by decide +kernel⟩

theorem terminal : Terminal (PhysStep machine) (graphOf stopped) :=
  PassiveGraph.terminal_of_passive machine stopped (by decide +kernel)

theorem ordinary_blocked : Readback.graphRoot? (graphOf (erase stopped)) = none := by decide +kernel

theorem keyed : GroupedKeyedObservation.atFuel (graphOf stopped) 40 = some nf := by
  rw [GroupedKeyedObservation.representative stopped (by decide +kernel)]
  decide +kernel

theorem retained : RetainedRoot.physical (graphOf stopped) nf := by
  change RetainedRoot.atRoot (graphOf (erase stopped)) _ _
  simp only [RetainedRoot.atRoot,ordinary_blocked]
  exact ⟨40,keyed⟩

def liveStart := start implementation placement source closed
def liveStop : Live implementation := ⟨graphOf stopped,placement,source,_,closed,physical.steps⟩

theorem every_maximal (run : MaximalRun (RunStep implementation) liveStart outcome) :
    outcome = some (56,liveStop) ∧
      ∀ v, RetainedRoot.physical liveStop.val v ↔ source.NormalFormOf v := by
  obtain ⟨u,out,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) physical liveStart rfl
  have same : u = liveStop := Subtype.ext out
  have known : Trace (LiveFire implementation) charges liveStart liveStop := same ▸ path
  have halt : Terminal (RunStep implementation) liveStop := fun v ⟨c,step⟩ => terminal v.val ⟨c,step⟩
  refine ⟨by simpa only [events.1] using PhysicalSquare.maximal known.steps halt run,fun v => ?_⟩
  exact ⟨fun read => RetainedRoot.physical_unique retained read ▸ MixedGroupedCounterexample.normalizes,
    fun normal => MixedGroupedCounterexample.normalizes.unique normal ▸ retained⟩

end Mixed

namespace Repeated
open SecondMeetingBinding (Site)

private def input := init RepeatedTrace.placement RepeatedSource.source
def script (alt : Bool) (s : Site) :=
  ((FirstCommSeed.state alt).past.reverse.map fun f => (f.positiveId,f.negativeId)) ++ [(s.pos alt,s.neg alt)]

/-- In both original prefix orders each of the three available second
    meetings can be scheduled immediately after COMM. The rule chooses ANN. -/
theorem next_ann (alt : Bool) (s : Site) :
    ∃ cs h, replay input (script alt s) = some (cs,h) ∧
      Trace (Fire machine) cs (graphOf input) (graphOf h) ∧
      cs.filterMap (fun c => c.commit.bind Action.pairing) = [false,true] ∧
      ∀ moves, s.Seen moves →
        (cs.filterMap (fun c => c.commit.bind Action.pairing)).getLast? =
          BindingChoice.select (s.probe moves (FirstCommSeed.state alt) (s.pos alt) (s.neg alt)) := by
  have ok : (replay input (script alt s)).any (fun (cs,_) =>
      cs.filterMap (fun c => c.commit.bind Action.pairing) == [false,true]) = true := by
    cases alt <;> cases s with
    | outerIdentity => decide +kernel
    | grid use => cases use <;> decide +kernel
  obtain ⟨⟨cs,h⟩,run,answers⟩ := (Option.any_eq_true _ _).mp ok
  refine ⟨cs,h,run,(replay_trace run).1,beq_iff_eq.mp answers,fun moves seen => ?_⟩
  rw [beq_iff_eq.mp answers]
  exact (SecondMeetingBinding.select_ann (o := fun _ _ _ => false) alt s .nil rfl seen).symm

end Repeated
end S8S10.PortOrigin.FrontCopyExamples
