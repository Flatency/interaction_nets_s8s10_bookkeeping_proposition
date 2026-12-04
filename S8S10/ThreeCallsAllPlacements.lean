import S8S10.ThreeCallsPlacementChecks

namespace S8S10.PortOrigin.ThreeCallsAllPlacements

open ThreeCallsIncidence (term identity closed)
open Schedule (Trace Terminal Unlabelled MaximalRun)
open SourceTableSemantics (Fires)
open BodyReturnPorts (pins)
open RepresentativePortReplay (GraphWitness)

private theorem endpoint (A : Placement) :
    ReferenceCertificate.stopped (run (refInit A term)).2.net = true ∧
    Readback.graphRoot? (graphOf (run (refInit A term)).2.net) = some identity := by
  obtain ⟨m,mem,same⟩ := AffinePlacements.covers term A
  have ok := List.all_eq_true.mp all_checked m mem
  simpa only [accepted,refInit,same,Bool.and_eq_true,beq_iff_eq] using ok

private theorem halt (A : Placement) : Terminal (RefStep (fun _ _ _ => false)) (run (refInit A term)).2 :=
  (ReferenceCertificate.stopped_iff _ _).mp (endpoint A).1

/-- Every arbitrary finite lexical prefix retains all its frames after
    requiring a family witness. No equality of physical ids across
    alternative schedules or shared choice of reduction order is assumed. -/
theorem prefixes (A : Placement) : Trace (Fires lexical term) fs (refInit A term) u ↔
    Trace (Fires witnessed term) fs (refInit A term) u :=
  SourceAllowedRuns.AgreesFrom.traces (FamilyWitnessErasure.agrees closed (path A) (halt A)) .nil

/-- Every waiting pair on every allowed prefix has a complete port
    observation, independent of the chosen history exposing these ports. -/
theorem waiting (pre : Trace (Fires lexical term) fs (refInit A term) u) (live : HistoryOracle.LiveFan u i j) :
    ∃ k p xs d, ProducerBindingTransport.key u i j = some k ∧ pins term u.initialNet k = some p ∧
      GraphWitness term p xs ∧ BindingChoice.select p.cells = some d ∧
      (∃ qs, witnessed term u i j qs p.cells) ∧
      ∀ v a b, v.initialNet = u.initialNet → ProducerBindingTransport.key v a b = some k →
        ∀ ps rows, witnessed term v a b ps rows ↔ CopyScopeHistory.developed p term ps rows :=
  FamilyWitnessReference.site_of_terminal closed (path A) (halt A) ((prefixes A).mp pre) live

theorem maximal (A : Placement) (schedule : MaximalRun (Unlabelled (Fires lexical term)) (refInit A term) out) :
    ∃ u, out = some ((run (refInit A term)).1.length,u) ∧
      graphOf u.net = graphOf (run (refInit A term)).2.net ∧
      Readback.graphRoot? (graphOf u.net) = some identity ∧
      ∀ v, Readback.graphRoot? (graphOf u.net) = some v ↔ LampingProjection.LampingResult term v := by
  have cert := (SourceAllowedRuns.AgreesFrom.maximal (FamilyWitnessErasure.agrees closed (path A) (halt A))).mp schedule
  obtain ⟨u,done_,_,bare⟩ := (FamilyWitnessReference.terminal_input closed (path A) (halt A)).2 cert
  refine ⟨u,done_,bare,bare ▸ (endpoint A).2,fun v => ?_⟩
  rw [bare,(endpoint A).2,Option.some.injEq,LampingProjection.lampingResult_iff closed]
  exact ⟨fun eq => eq ▸ ThreeCallsIncidence.normal,ThreeCallsIncidence.normal.unique⟩

end S8S10.PortOrigin.ThreeCallsAllPlacements
