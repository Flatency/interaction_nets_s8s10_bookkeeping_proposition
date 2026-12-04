import S8S10.AmbientCopyObservation
import S8S10.AmbientCopyNormal
import S8S10.FrontCopyObserverSpec

namespace S8S10.PortOrigin.AmbientCopySpec

open GroupedRequestMachine (erase eraseTag)
open FrontCopyMachine (implementation)
open FrontCopyFanHistory (compareRequests)
open FrontCopyFanRefinement (interpretation BoundedCopies)
open Schedule (Steps Terminal)

/-- Use the ordinary root read when it succeeds; on a shared root consult
    the copy histories at the enclosing lambdas as well as the fan records. -/
def physical : FrontCopyObserverSpec.Reader := fun g =>
  RetainedRoot.atRoot (Graph.mapLabels eraseTag g) (AmbientCopyObservation.observation g)

theorem unique (a : physical g v) (b : physical g w) : v = w := by
  unfold physical RetainedRoot.atRoot at a b
  split at a <;> rename_i eqn <;> rw [eqn] at b
  · exact a.symm.trans b
  · exact AmbientCopyObservation.unique a b

/-- An observer for this particular history discipline. Records are
    reconstructed from native frames without inspecting the physical run. -/
def reference : ReferenceObservation where
  denotes r := physical (graphOf (FrontCopyReplay.decode r))
  unique := unique

/-- A successful ordinary read fixes the ambient observer's result, regardless
    of the causal records in the reference history. -/
theorem of_ordinary (ordinary : ReadsRoot r.net t) : reference.denotes r v ↔ t = v := by
  change RetainedRoot.atRoot (graphOf (erase (FrontCopyReplay.decode r))) _ v ↔ t = v
  rw [show erase (FrontCopyReplay.decode r) = r.net from GroupedRequestMachine.erase_decorate ..]
  exact RetainedRoot.ordinary ordinary

theorem agreement : FrontCopyObserverSpec.Agreement physical reference := fun _ _ _ _ => Iff.rfl

theorem terminal_normal (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (stop : Terminal (RefStep o) r) (seen : reference.denotes r v) : v.normal = true := by
  let raw := FrontCopyReplay.decode r
  have bare : erase raw = r.net := GroupedRequestMachine.erase_decorate ..
  change RetainedRoot.atRoot (graphOf (erase raw)) _ v at seen
  rw [bare] at seen
  cases root : Readback.graphRoot? (graphOf r.net) with
  | some w =>
    have eq : w = v := by simpa only [RetainedRoot.atRoot,root] using seen
    exact DemandPhase.terminal_normal closed pre stop ((Readback.graphRoot_spec (graphOf r.net) v).mpr (eq ▸ root))
  | none =>
    obtain ⟨m,h⟩ : AmbientCopyObservation.observation (graphOf raw) v := by
      simpa only [RetainedRoot.atRoot,root] using seen
    have wf := reference_compiled_wellFormed closed pre
    have ids : (raw.nodes.map Prod.fst).Nodup := by
      simpa [raw,FrontCopyReplay.decode,GroupedRequestMachine.decorate,List.map_map,Function.comp_def]
        using ReachableNodeIds.of_wellFormed wf
    rw [AmbientCopyObservation.representative raw ids] at h
    obtain ⟨phase⟩ := DemandPhase.reachable closed pre
    have quiet := (ref_terminal_iff o r).mp stop
    rw [← bare] at phase quiet
    exact AmbientCopyRead.normal_of_hot phase quiet phase.pin h

/-- The full specification for this observer reduces to a source conversion
    check and the outstanding conservative termination class, once the local
    rule has been justified outside the seven source observations. -/
theorem meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : SourceOracleCompletion.Outside remaining compareRequests) :
    MeetsSpec (SourceOracleCompletion.meaning remaining) (SourceOracleCompletion.oracle provide remaining)
        implementation interpretation physical (fun _ u => u) reference ↔
      (∀ {A t k r}, t.Closed → ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
        ∃ v, reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
        BoundedCopies allLAPP t) :=
  FrontCopyObserverSpec.front_spec provide outside agreement terminal_normal

open FrontCopySoundnessTest (normalForm terminalNet source closed placement)

theorem duplicated_four (run : Schedule.MaximalRun (RunStep implementation)
    (start implementation placement source closed) out) :
    ∃ h, out = some (64,h) ∧ ∀ v, physical h.val v ↔ source.NormalFormOf v := by
  obtain ⟨h,done_,net,reads⟩ := AmbientCopyObservation.every_maximal run
  refine ⟨h,done_,fun v => ?_⟩
  rw [net] at reads ⊢
  change RetainedRoot.atRoot (graphOf (erase terminalNet)) _ v ↔ _
  simpa only [RetainedRoot.atRoot,FrontCopySoundnessTest.ordinary_blocked] using reads v

open InterleavedErasureCollision (rowsColored columnsColored rowsNF columnsNF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The reader distinguishes the two variable bindings even though the
    two terminals have portwise isomorphic erasures. -/
theorem interleaved_bindings :
    physical (graphOf rowsColored) rowsNF ∧ physical (graphOf columnsColored) columnsNF := by
  have left : Readback.graphRoot? (graphOf (erase rowsColored)) = none := by decide +kernel
  have right : Readback.graphRoot? (graphOf (erase columnsColored)) = none := by decide +kernel
  change RetainedRoot.atRoot (graphOf (erase rowsColored)) _ _ ∧
    RetainedRoot.atRoot (graphOf (erase columnsColored)) _ _
  simp only [RetainedRoot.atRoot,left,right]
  exact ⟨⟨12,by decide +kernel⟩,⟨12,by decide +kernel⟩⟩

end S8S10.PortOrigin.AmbientCopySpec
