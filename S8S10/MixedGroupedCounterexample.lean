import S8S10.KeyedReadObstruction
import S8S10.BadGroupedTerminal

namespace S8S10.PortOrigin.MixedGroupedCounterexample

open Term (var lam app)
open GroupedRequestMachine (Node Record init erase machine implementation)
open GroupedThreeUseRuns (replay replay_trace trace_physical)

private def dup := lam (app (var 0) (var 0))
private def compose := lam (lam (lam (app (var 2) (app (var 1) (var 0)))))

/-- λh. (D (B D)) (λz.h z), with D = λx.x x and B = λf g x.f (g x). -/
def source := lam (app (app dup (app compose dup)) (lam (app (var 1) (var 0))))
private def hz := app (var 1) (var 0)
private def arm := app (var 0) (lam (app hz hz))
def nf := lam (app arm arm)
def placement : Placement := fun path => path.length % 3 != 0

theorem closed : source.Closed := by simp [source,dup,compose,Term.Closed,Term.Scoped]
theorem normalizes : source.NormalFormOf nf := Term.normalizeFor_sound (fuel := 40) (by decide +kernel)

def script : List (Nat × Nat) :=
  [(1,0),(4,3),(7,6),(21,5),(8,24),(27,25),(9,30),(31,26),(10,34),(35,2),
   (33,12),(37,41),(22,39),(28,43),(32,44),(16,40),(29,11),(46,38),(42,45),(13,23),
   (46,44),(45,43),(47,15),(51,14),(56,48),(52,55),(17,50),(55,54),(19,58),(61,59),
   (66,60),(56,68),(62,70),(74,71),(36,49),(74,53),(69,77),(78,20),(76,57),(84,73),
   (83,65),(75,81),(92,85),(91,88),(79,94),(102,97),(101,100),(93,82),(96,86),(99,89)]

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def result := replay (init placement source) script
private theorem success : result.isSome := by decide +kernel
def charges := (result.get success).1
def stopped := (result.get success).2

theorem physical : Schedule.Trace (Fire machine) charges (graphOf (init placement source)) (graphOf stopped) :=
  trace_physical (replay_trace (Option.some_get success).symm).1

theorem costs : charges.length = 50 ∧
    charges.filterMap (fun c => c.commit.bind Action.pairing) = [true,true,true,false,true,true,false,true] :=
  ⟨(replay_trace (Option.some_get success).symm).2,by decide +kernel⟩

theorem terminal : Schedule.Terminal (PhysStep machine) (graphOf stopped) :=
  PassiveGraph.terminal_of_passive machine _ (by decide +kernel)

theorem ordinary_blocked : Readback.graphRoot? (graphOf (erase stopped)) = none := by decide +kernel

theorem ordinary_none (k : Nat) : Readback.readAt (erase stopped) k [] (.pin 0) = none := by
  cases hit : Readback.readAt (erase stopped) k [] (.pin 0) with
  | none => rfl
  | some v =>
    have read : GraphReadsRoot (graphOf (erase stopped)) v := ⟨k,hit⟩
    exact False.elim (Option.noConfusion (ordinary_blocked.symm.trans ((Readback.graphRoot_spec _ _).mp read)))

/-- At an application only, true picks the argument. The lexical environment
    and every routing decision are carried by the actual keyed visitor. -/
private def descend : List Bool → LineageRootObservation.Cursor GroupedStackOrder.Key →
    Option (LineageRootObservation.Cursor GroupedStackOrder.Key)
  | [],cur => some cur
  | side :: rest,cur => do
    match ← LineageRootObservation.visit (erase stopped) (GroupedStackOrder.keyAt stopped) cur with
    | .lam b | .hop b => descend rest b
    | .app f x => descend rest (if side then x else f)
    | .var _ => none

private def failingCursor := descend [false,false,false,true,false,false,false,false,true,true,false] ⟨[],fun _ => [],.pin 0⟩

/-- The reader takes the right exit of positive fan 87. That wire reaches
    binder 95 in the body of λ98, where only λ98 and λ18 are in scope. -/
theorem wrong_binder :
    failingCursor.map (fun c => (c.env,c.sink)) = some ([98,18],.port 87 2) ∧
      Readback.view (erase stopped) (.port 87 2) = .binder 95 := by
  refine ⟨by decide +kernel,?_⟩
  have wire : Readback.mate (erase stopped) (.port 87 2) = some (.port 95 1) := by decide +kernel
  have tag : Readback.label (erase stopped) 95 = some .lam := by decide +kernel
  simp only [Readback.view,wire,tag]
  rfl

theorem obstructed : KeyedReadObstruction.blockedAt stopped 12 [] (fun _ => []) (.pin 0) = true := by decide +kernel

theorem keyed_none (k : Nat) : GroupedKeyedObservation.atFuel (graphOf stopped) k = none := by
  cases seen : GroupedKeyedObservation.atFuel (graphOf stopped) k with
  | none => rfl
  | some v => exact False.elim (KeyedReadObstruction.not_reads obstructed v ⟨k,seen⟩)

theorem no_correct_read : BadGroupedTerminal.NoCorrectRead source (graphOf stopped) :=
  BadGroupedTerminal.NoCorrectRead.unreadable ordinary_blocked keyed_none

theorem not_meets (meaning : Paired) (o : Oracle) (I : Interpretation Record Empty) (F : Cost.Bound)
    (obs : ReferenceObservation) : ¬ MeetsSpec meaning o implementation I RetainedRoot.physical F obs :=
  BadGroupedTerminal.not_meets closed physical terminal no_correct_read

theorem not_adequate (meaning : Paired) : ¬ ReferenceAdequate meaning
    ResidualRequestAlignment.compareRequests ResidualRequestReadback.observation :=
  BadGroupedTerminal.not_adequate closed physical terminal no_correct_read

theorem every_native_maximal (run : Schedule.MaximalRun (RefStep ResidualRequestAlignment.compareRequests)
    (refInit placement source) outcome) :
    ∃ r, outcome = some (50,r) ∧ ¬ ∃ v, ResidualRequestReadback.observation.denotes r v ∧ source.NormalFormOf v := by
  simpa only [costs.1] using BadGroupedTerminal.every_native_maximal closed physical terminal no_correct_read run

theorem every_physical_maximal (run : Schedule.MaximalRun (RunStep implementation)
    (start implementation placement source closed) outcome) :
    ∃ h : Live implementation, outcome = some (50,h) ∧ h.val = graphOf stopped ∧
      BadGroupedTerminal.NoCorrectRead source h.val := by
  obtain ⟨h,out,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) physical
    (start implementation placement source closed) rfl
  have halt : Schedule.Terminal (RunStep implementation) h := by
    rintro v ⟨c,step⟩
    exact terminal v.val ⟨c,out ▸ (step : Fire machine h.val c v.val)⟩
  exact ⟨h,by simpa only [costs.1] using PhysicalSquare.maximal path.steps halt run,out,out ▸ no_correct_read⟩

end S8S10.PortOrigin.MixedGroupedCounterexample
