import S8S10.SoleFanTerminalAgreement

namespace S8S10.PortOrigin.MultiUseReadbackExample

open Term (lam var app)
open Trace (Move runScript scriptOK)
open GroupedRequestMachine (init erase machine)
open GroupedRequestMachine (implementation)

/-- Under λh, the three uses of x copy F = λz.h z. The two β steps
    yield (h F) F; the two occurrences of F still bind z separately. -/
private def arg := lam (app (var 1) (var 0))
def source := lam (app (lam (app (app (var 0) (var 0)) (var 0))) arg)
def nf := lam (app (app (var 0) arg) arg)
def eager : Placement := fun _ => true

theorem closed : source.Closed := by simp [source,arg,Term.Closed,Term.Scoped]
theorem normalizes : source.NormalFormOf nf := Term.normalizeFor_sound (fuel := 2) (by decide +kernel)

private def moves : List Move := [
  ⟨1,0,.lam,.nfrcNeg⟩, ⟨11,9,.nfrcPos,.app⟩, ⟨3,2,.lam,.app⟩, ⟨8,6,.lam,.dupNeg⟩,
  ⟨17,7,.lam,.dupNeg⟩, ⟨16,5,.lam,.app⟩, ⟨15,19,.nfrcPos,.dupNeg⟩, ⟨25,23,.nfrcPos,.dupNeg⟩,
  ⟨24,4,.nfrcPos,.app⟩, ⟨32,12,.nfrcPos,.nfrcNeg⟩, ⟨21,31,.lam,.nfrcNeg⟩,
  ⟨28,34,.nfrcPos,.nfrcNeg⟩, ⟨18,14,.dupPos,.nfrcNeg⟩, ⟨22,35,.dupPos,.nfrcNeg⟩,
  ⟨33,38,.nfrcPos,.nfrcNeg⟩, ⟨20,34,.lam,.nfrcNeg⟩, ⟨27,42,.nfrcPos,.nfrcNeg⟩, ⟨41,37,.nfrcPos,.nfrcNeg⟩]

def finish := runScript (refInit eager source) moves
private def addresses := moves.map fun m => (m.i,m.j)
private def replay := GroupedThreeUseRuns.replay (init eager source) addresses

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem run (o : Oracle) : Schedule.Steps (RefStep o) 18 (refInit eager source) finish :=
  Trace.script_reachable o _ moves (by decide +kernel)

theorem stopped (o : Oracle) : Schedule.Terminal (RefStep o) finish :=
  (ReferenceCertificate.stopped_iff o _).mp (by decide +kernel)

theorem no_fan_fan : ∀ f ∈ finish.past, f.action.pairing = none := by
  have checked : finish.past.all (·.action.pairing.isNone) = true := by decide +kernel
  simpa only [Option.isNone_iff_eq_none,List.all_eq_true] using checked

/-- The first negative fan has a two-leaf subtree on its second auxiliary,
    so the former immediate-leaf initializer loses both requests. -/
def initialInput : Lineage.Input := ⟨source,.port 0 0,compileRoot eager source,[]⟩

theorem old_forks :
    (6,.dupNeg) ∈ initialInput.net.nodes ∧ (7,.dupNeg) ∈ initialInput.net.nodes ∧
    Readback.mate initialInput.net (.port 6 2) = some (.port 7 0) ∧
    (Lineage.inputLabels initialInput).lookup 6 = none ∧ (Lineage.inputLabels initialInput).lookup 7 = none := by
  decide +kernel

theorem stuck : Readback.mate finish.net (.port 13 1) = some (.port 36 0) ∧
    Readback.label finish.net 36 = some .dupPos ∧ Readback.view finish.net (.port 13 1) = .stuck := by
  exact ⟨by decide +kernel,by decide +kernel,rfl⟩

theorem unreadable (v : Term) : ¬ ReadsRoot finish.net v := by
  have noneAtBound : Readback.readAt finish.net (Readback.fuelBound finish.net) [] (.pin 0) = none := by decide +kernel
  intro seen
  have accepted := Readback.readsRoot_iff_bound.mp seen
  rw [noneAtBound] at accepted
  contradiction

private theorem valid : replay.isSome := by decide +kernel
def colored := (replay.get valid).2
def charges := (replay.get valid).1

theorem grouped :
    Schedule.Trace (Fire machine) charges (graphOf (init eager source)) (graphOf colored) ∧
    charges.length = 18 ∧ Schedule.Terminal (PhysStep machine) (graphOf colored) ∧ erase colored = finish.net := by
  obtain ⟨tr,len⟩ := GroupedThreeUseRuns.replay_trace (show GroupedThreeUseRuns.replay (init eager source) addresses =
    some (charges,colored) from (Option.some_get valid).symm)
  exact ⟨GroupedThreeUseRuns.trace_physical tr,len,
    PassiveGraph.terminal_of_passive machine _ (by decide +kernel),by decide +kernel⟩

theorem grouped_read : GroupedKeyedObservation.Reads (graphOf colored) nf := by
  refine ⟨30,?_⟩
  rw [GroupedKeyedObservation.representative colored (by decide +kernel)]
  decide +kernel

/-- Even the original history-assisted reader fails at every fuel. Its
    syntax traversal enters the terminal negative fan 26 at the function
    of APP 30, where the missing initial request has left no key. -/
theorem old_keyed_fails (k : Nat) : LineageRootObservation.atFuel finish k = none := by
  let book := Lineage.history initialInput finish.past
  let keys := LineageRootObservation.keyAt book
  have parsed : LineageRootObservation.requests? finish = some book := by
    rw [LineageRootObservation.requests?,LineageRootObservation.input_of_steps closed (run (fun _ _ _ => false))]
    rfl
  have noKey : keys 26 = none := by decide +kernel
  have root : Readback.view finish.net (.pin 0) = .abstraction 10 := rfl
  have body : Readback.view finish.net (.port 10 2) = .application (.port 30 0) (.port 30 1) := rfl
  have fn : Readback.view finish.net (.port 30 0) = .follow (.port 26 0) := rfl
  have failed (n : Nat) : LineageRootObservation.read finish.net keys n ⟨[10],fun _ => [],.port 30 0⟩ = none := by
    cases n <;> simp [LineageRootObservation.read,LineageRootObservation.visit,fn,noKey]
  have inner (n : Nat) : LineageRootObservation.read finish.net keys n ⟨[10],fun _ => [],.port 10 2⟩ = none := by
    cases n <;> simp [LineageRootObservation.read,LineageRootObservation.visit,body,failed]
  simp only [LineageRootObservation.atFuel,parsed]
  change LineageRootObservation.read finish.net keys k ⟨[],fun _ => [],.pin 0⟩ = none
  cases k <;> simp [LineageRootObservation.read,LineageRootObservation.visit,root,inner]

theorem interval_read : SourceIntervalReadback.atFuel finish 30 = some nf := by decide +kernel

private def owner : Source.Addr := [.body,.fn]
private def firstUse := owner ++ [.body,.fn,.fn]
private def middleUse := owner ++ [.body,.fn,.arg]
private def lastUse := owner ++ [.body,.arg]
private def upper : SourceForkRequests.Request := ⟨owner,middleUse,[firstUse],[middleUse,lastUse]⟩
private def lower : SourceForkRequests.Request := ⟨owner,lastUse,[middleUse],[lastUse]⟩

/-- The two requests share one lexical binder. Their cuts separate the
    three uses as 1|23 and 2|3. The positive and negative terminal fans
    independently recover the same complete interval for each cut. -/
theorem request_intervals :
    SourceForkRequests.lookup eager source 6 = some upper ∧
    SourceForkRequests.lookup eager source 7 = some lower ∧
    [26,29,36,39].map (SoleFanAncestry.ancestor finish.past) = [some 6,some 7,some 6,some 7] ∧
    [26,29,36,39].map (SourceIntervalReadback.request? finish) = [some upper,some lower,some upper,some lower] := by
  decide +kernel

theorem retained_physical : RetainedRoot.physical (graphOf colored) nf := by
  change RetainedRoot.atRoot (graphOf (erase colored)) _ nf
  have bare : Readback.graphRoot? (graphOf finish.net) = none := by decide +kernel
  have erased := grouped.2.2.2
  simp only [RetainedRoot.atRoot,erased,bare]
  exact grouped_read

def liveStart := start implementation eager source closed

theorem known_live : ∃ t : Live implementation, t.val = graphOf colored ∧
    Schedule.Trace (LiveFire implementation) charges liveStart t ∧ Schedule.Terminal (RunStep implementation) t := by
  obtain ⟨t,eq,trace⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) grouped.1 liveStart rfl
  refine ⟨t,eq,trace,?_⟩
  rintro u ⟨c,step⟩
  exact grouped.2.2.1 u.val ⟨c,eq ▸ (step : Fire machine t.val c u.val)⟩

/-- Every maximal physical schedule, including a candidate infinite
    schedule, has exactly this finite length and this full retained endpoint. -/
theorem every_physical (schedule : Schedule.MaximalRun (RunStep implementation) liveStart outcome) :
    ∃ t, outcome = some (18,t) ∧ t.val = graphOf colored ∧
      (∀ v, RetainedRoot.physical t.val v ↔ source.NormalFormOf v) := by
  obtain ⟨t,eq,trace,halt⟩ := known_live
  refine ⟨t,by simpa [grouped.2.1] using PhysicalSquare.maximal trace.steps halt schedule,eq,?_⟩
  intro v
  rw [eq]
  exact ⟨fun h => RetainedRoot.physical_unique retained_physical h ▸ normalizes,
    fun norm => normalizes.unique norm ▸ retained_physical⟩

private theorem no_pairing_in_witness : ∀ c ∈ charges, c.commit.bind Action.pairing = none := by
  have absent : charges.all (fun c => (c.commit.bind Action.pairing).isNone) = true := by decide +kernel
  intro c mem
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp absent c mem)

theorem every_prefix_separate
    (pre : Schedule.Trace GroupedReferenceProjection.Framed fs (init eager source) raw) :
    SoleFanAncestry.separate fs.reverse = true := by
  obtain ⟨_,_,trace,halt⟩ := known_live
  exact SoleFanTerminalAgreement.all_separate trace halt no_pairing_in_witness pre

theorem every_reference [DecidableEq K] (afterMeeting : RefState → Nat → Option K)
    (o : Oracle) (schedule : Schedule.MaximalRun (RefStep o) (refInit eager source) outcome) :
    ∃ r, outcome = some (18,r) ∧ ∀ v,
      (IntervalRoot.reference afterMeeting).denotes r v ↔ source.NormalFormOf v := by
  obtain ⟨u,eq,trace,halt⟩ := known_live
  obtain ⟨r,result,reads⟩ :=
    SoleFanTerminalAgreement.maximal_reference afterMeeting trace halt no_pairing_in_witness o schedule
  refine ⟨r,by simpa only [grouped.2.1] using result,fun v => (reads v).trans ?_⟩
  rw [eq]
  exact ⟨fun seen => RetainedRoot.physical_unique retained_physical seen ▸ normalizes,
    fun norm => normalizes.unique norm ▸ retained_physical⟩

/-- At both ends of the comparison, the answer is exactly the source β-NF. -/
theorem interval_and_physical (v : Term) :
    (SourceIntervalReadback.observation.denotes finish v ↔ source.NormalFormOf v) ∧
    (GroupedKeyedObservation.Reads (graphOf colored) v ↔ source.NormalFormOf v) := by
  have fixed : SourceIntervalReadback.observation.denotes finish nf := ⟨30,interval_read⟩
  exact ⟨⟨fun seen => SourceIntervalReadback.observation.unique fixed seen ▸ normalizes,
      fun norm => normalizes.unique norm ▸ fixed⟩,
    ⟨fun seen => GroupedKeyedObservation.unique grouped_read seen ▸ normalizes,
      fun norm => normalizes.unique norm ▸ grouped_read⟩⟩

end S8S10.PortOrigin.MultiUseReadbackExample
