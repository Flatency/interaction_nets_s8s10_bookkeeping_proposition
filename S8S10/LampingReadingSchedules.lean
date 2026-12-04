import S8S10.LampingReadingAudit
import S8S10.LampingRepeatedReference
import S8S10.LampingOpenContactAudit

namespace S8S10.PortOrigin.LampingReadingSchedules

open Lamping
open LampingReadingSpec (Determines PermittedFire)
open LampingReadingAudit (check)
open Source (openSource)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace MaximalRun Unlabelled)

private def openScripts : List (List Lambda.Path) :=
  let p := Source.innerRedex.map LampingProjection.direction
  [[],[p],[p,p]]

private def openCheck (A : Placement) :=
  (OpenPlacementResult.finish A).any fun z => LampingContactAudit.checkTraceWith
    (fun g pair => check openSource g pair 8 openScripts) z.past.reverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem open_markings :
    (AffinePlacements.markings openSource).all (fun m => openCheck (AffinePlacements.place m)) = true := by
  decide +kernel

/-- All source readings are checked simultaneously for each effective
    APP/LAPP marking, including the eight markings with an eager return. -/
theorem open_rigid (A : Placement) : Determines openSource (refInit A openSource) compareRequests := by
  obtain ⟨m,hm,net⟩ := AffinePlacements.covers openSource A
  have eq : refInit (AffinePlacements.place m) openSource = refInit A openSource := congrArg (fun g => RefState.mk g []) net
  have checked := List.all_eq_true.mp open_markings m hm
  simp only [openCheck,OpenPlacementResult.finish,eq] at checked
  obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
  change (OpenPlacementResult.finish A).any _ = true at checked
  rw [found] at checked
  intro k r p n pre live
  exact LampingReadingAudit.determines OpenPlacementResult.closed LampingOpenContactAudit.legal
    (LocalTerminalDriver.frames found) (ReferenceDriver.sound found).2 checked pre live

private def repeatedScripts : List (List Lambda.Path) := [[],[[]]]

private theorem repeated_legal : ∀ ps ∈ repeatedScripts, LampingContactAudit.Legal RepeatedSource.source ps := by
  intro ps mem
  simp only [repeatedScripts,List.mem_cons,List.not_mem_nil,or_false] at mem
  obtain rfl | rfl := mem
  · exact ⟨_,.nil _,.nil _,rfl⟩
  · exact ⟨_,.single RepeatedLampingFamily.first,.step (.nil _) (LampingProjection.initial_family _),rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem repeated_checks : ∀ i : Fin 6, check RepeatedSource.source RepeatedTrace.initial.net
    (RepeatedAllScheduleContacts.producer i) 7 repeatedScripts = some (decide (i ≠ 0)) := by decide +kernel

theorem repeated_rigid : Determines RepeatedSource.source RepeatedTrace.initial compareRequests := by
  intro k r p n pre live
  obtain ⟨i,named,classified⟩ := RepeatedAllScheduleContacts.live_class pre live
  rw [RepeatedAllScheduleContacts.decision pre live classified]
  apply LampingReadingAudit.exact_choice RepeatedCoverageFrontier.closed repeated_legal named (fuel := 7)
  rw [RefState.initialNet_of_steps pre]
  exact repeated_checks i

/-- A maximal schedule of the set-valued reference includes the choices
    at every exposed fan. Both completeness and terminal readback here
    concern that relation directly. -/
theorem open_maximal (A : Placement) :
    ∃ k, 21 ≤ k ∧ k ≤ 40 ∧
      (∃ z, MaximalRun (Unlabelled (PermittedFire openSource)) (refInit A openSource) (some (k,z))) ∧
      ∀ {out}, MaximalRun (Unlabelled (PermittedFire openSource)) (refInit A openSource) out →
        ∃ z, out = some (k,z) ∧ ∀ v, AmbientCopySpec.reference.denotes z v ↔ openSource.NormalFormOf v := by
  obtain ⟨z,found,lo,hi,_,verified⟩ := OpenPlacementResult.certificate A
  have full := LocalTerminalDriver.frames found
  obtain ⟨test,_⟩ := BinderNeighborSpec.verify_iff.mp verified
  obtain ⟨halt,reads,nf⟩ := (AmbientResultCertificate.exists_verify_iff OpenPlacementResult.closed full.steps).mp
    ⟨_,_,test⟩
  have rigid : Determines openSource (refInit A openSource) compareRequests := @open_rigid A
  refine ⟨z.past.reverse.length,by simpa using lo,by simpa using hi,
    ⟨z,(LampingReadingSpec.maximal_iff rigid).mpr (.finite full.steps halt)⟩,?_⟩
  intro out run
  obtain ⟨r,eq,obs⟩ := LampingContactAudit.maximal_of_traces (FrontCopyObserverSpec.refinement AmbientCopySpec.agreement)
    (fun e => FrontCopyMachine.commit_visible e) OpenPlacementResult.closed (fun tr => tr) full.steps halt
    ((LampingReadingSpec.maximal_iff rigid).mp run)
  exact ⟨r,eq,fun v => (obs v).trans ⟨fun h => (AmbientCopySpec.reference.unique reads h) ▸ nf,
    fun h => nf.unique h ▸ reads⟩⟩

theorem repeated_maximal (run : MaximalRun (Unlabelled (PermittedFire RepeatedSource.source)) RepeatedTrace.initial out) :
    ∃ r, out = some (39,r) ∧ ∀ v, AmbientCopySpec.reference.denotes r v ↔ RepeatedSource.source.NormalFormOf v := by
  let rem : Paired := fun _ _ _ => False
  have full := RepeatedAllScheduleContacts.full
  have halt := RepeatedAllScheduleContacts.halted
  obtain ⟨count,obs⟩ := LampingRepeatedReference.terminal_read rem ((LampingRepeatedReference.steps rem).mpr full.steps)
    ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp halt))
  obtain ⟨r,eq,same⟩ := LampingContactAudit.maximal_of_traces (FrontCopyObserverSpec.refinement AmbientCopySpec.agreement)
    (fun e => FrontCopyMachine.commit_visible e) RepeatedCoverageFrontier.closed (fun tr => tr) full.steps halt
    ((LampingReadingSpec.maximal_iff repeated_rigid).mp run)
  exact ⟨r,by rwa [← count],fun v => (same v).trans (obs v)⟩

end S8S10.PortOrigin.LampingReadingSchedules
