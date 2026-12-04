import S8S10.FrontCopyControls
import S8S10.FrontCopyFanRefinement

namespace S8S10.PortOrigin.FrontCopySoundnessTest

open Term (var app lam)
open GroupedRequestMachine (Node Record erase init)
open GroupedChurchCounterexample (two four)
open FrontCopyMachine (machine implementation)
open FrontCopyFanHistory (compareRequests)
open FrontCopyTerminal (fanObservation)
open Schedule (Trace Steps Terminal MaximalRun)

/-- λh.(λx.h x x) (two two), with every application eager. -/
def source : Term := lam (app (lam (app (app (var 1) (var 0)) (var 0))) (app two two))
def placement : Placement := fun _ => true
def normalForm : Term := lam (app (app (var 0) four) four)

theorem closed : source.Closed := by simp [source,two,Term.Closed,Term.Scoped]
theorem normalizes : source.NormalFormOf normalForm :=
  Term.normalizeFor_sound (fuel := 24) (by decide +kernel)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def result := FrontCopyControls.follow 64 (init placement source)
private theorem finishes : result.isSome := by decide +kernel
def charges := (result.get finishes).1
def terminalNet : Net Node := (result.get finishes).2

theorem physical : Trace (Fire machine) charges (graphOf (init placement source)) (graphOf terminalNet) :=
  FrontCopyControls.follow_sound (Option.some_get finishes).symm

theorem length : charges.length = 64 := by decide +kernel

theorem terminal : Terminal (PhysStep machine) (graphOf terminalNet) :=
  PassiveGraph.terminal_of_passive machine _ (by decide +kernel)

theorem ordinary_blocked : Readback.graphRoot? (graphOf (erase terminalNet)) = none := by decide +kernel

/-- Follow the actual root cursor. At applications the Boolean chooses argument
    (true) or function (false). At a lambda or fan there is only one successor. -/
private def failingCursor : Option (LineageRootObservation.Cursor GroupedStackOrder.Key) :=
  [false,true,false,false,false,true,true].foldlM (fun cur arg => do
    match ← LineageRootObservation.visit (erase terminalNet) (GroupedStackOrder.keyAt terminalNet) cur with
    | .lam b | .hop b => return b
    | .app f x => return if arg then x else f
    | .var _ => none) ⟨[],fun _ => [],.pin 0⟩

/-- From the right copy of four, APP 79's operand reaches positive fan 114.
    That fan has a request, but the cursor has no pending branch for it. -/
theorem empty_branch :
    failingCursor.map (fun c => (c.env,c.sink)) = some ([48,30,18],.port 79 1) ∧
    Readback.mate (erase terminalNet) (.port 79 1) = some (.port 114 0) ∧
    Readback.label (erase terminalNet) 114 = some .dupPos ∧
    (failingCursor.bind fun c => (GroupedStackOrder.keyAt terminalNet 114).map c.branches) = some [] := by
  decide +kernel

theorem obstructed : KeyedReadObstruction.blockedAt terminalNet 8 [] (fun _ => []) (.pin 0) = true := by
  decide +kernel

theorem no_retained (v : Term) : ¬ RetainedRoot.physical (graphOf terminalNet) v := by
  change ¬ RetainedRoot.atRoot (graphOf (erase terminalNet)) _ v
  simpa only [RetainedRoot.atRoot,ordinary_blocked] using KeyedReadObstruction.not_reads obstructed v

private abbrev liveStart := start implementation placement source closed
private def liveEnd : Live implementation := ⟨graphOf terminalNet,placement,source,_,closed,physical.steps⟩

private theorem liveTrace : Trace (LiveFire implementation) charges liveStart liveEnd := by
  obtain ⟨u,out,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) physical liveStart rfl
  exact (show u = liveEnd from Subtype.ext out) ▸ path

private theorem liveTerminal : Terminal (RunStep implementation) liveEnd :=
  fun next ⟨c,step⟩ => terminal next.val ⟨c,step⟩

theorem every_physical_maximal (run : MaximalRun (RunStep implementation)
    (start implementation placement source closed) out) :
    ∃ h, out = some (64,h) ∧ h.val = graphOf terminalNet ∧ ∀ v, ¬ RetainedRoot.physical h.val v :=
  ⟨liveEnd,by simpa only [length] using PhysicalSquare.maximal liveTrace.steps liveTerminal run,rfl,no_retained⟩

/-- The concrete public oracle reaches a 64-step terminal on the same closed
    term. Its retained history observer denotes no term at that state. -/
theorem reference_failure :
    ∃ r, Steps (RefStep compareRequests) 64 (refInit placement source) r ∧
      Terminal (RefStep compareRequests) r ∧ ∀ v, ¬ fanObservation.denotes r v := by
  let sim := FrontCopyFanRefinement.refinement
  obtain ⟨fs,r,run,paid,rel⟩ := sim.project (sim.initial placement source closed) liveTrace
  have count : (charges.filterMap Charge.commit).length = 64 := by decide +kernel
  rw [paid,List.length_map] at count
  exact ⟨r,count ▸ run.steps,sim.terminal_reflects rel liveTerminal,
    fun v seen => no_retained v ((sim.observe rel liveTerminal v).2 seen)⟩

theorem not_adequate (meaning : Paired) : ¬ ReferenceAdequate meaning compareRequests fanObservation := by
  obtain ⟨_,path,stop,empty⟩ := reference_failure
  intro base
  obtain ⟨v,seen,_⟩ := base.sound closed path stop
  exact empty v seen

/-- Changing the pairing meaning, oracle, interpretation, cost bound or
    reference observation cannot give this retained physical reader a result. -/
theorem not_meets (meaning : Paired) (o : Oracle) (I : Interpretation Record Empty)
    (F : Cost.Bound) (obs : ReferenceObservation) :
    ¬ MeetsSpec meaning o implementation I RetainedRoot.physical F obs := by
  rintro ⟨base,_,sim,_,_⟩
  obtain ⟨v,seen⟩ := (completed_sound base sim closed liveTrace liveTerminal).1
  exact no_retained v seen

end S8S10.PortOrigin.FrontCopySoundnessTest
