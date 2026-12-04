import S8S10.FrontCopyRefinement
import S8S10.FrontCopyFanHistory
import S8S10.KeyedTerminalNormal

namespace S8S10.PortOrigin.FrontCopyTerminal

open FrontCopyFanHistory (keyAt)
open GroupedRequestMachine (erase)

def atFuel (r : RefState) (k : Nat) :=
  LineageRootObservation.read r.net (keyAt r) k ⟨[],fun _ => [],.pin 0⟩

def fanObservation : ReferenceObservation where
  denotes r := RetainedRoot.atRoot (graphOf r.net) (fun v => ∃ k, atFuel r k = some v)
  unique := by
    intro r v w hv hw
    unfold RetainedRoot.atRoot at hv hw
    split at hv <;> rename_i h <;> rw [h] at hw
    · exact hv.symm.trans hw
    · obtain ⟨k,hv⟩ := hv
      obtain ⟨m,hw⟩ := hw
      exact Option.some.inj ((LineageRootObservation.read_mono hv (Nat.le_max_left k m)).symm.trans
        (LineageRootObservation.read_mono hw (Nat.le_max_right k m)))

theorem finite_read (closed : t.Closed) (pre : Schedule.Steps (RefStep o) l (refInit A t) r) (k : Nat) :
    atFuel r k = GroupedKeyedObservation.atFuel (graphOf (FrontCopyReplay.decode r)) k := by
  have wf := reference_compiled_wellFormed closed pre
  have ids : ((FrontCopyReplay.decode r).nodes.map Prod.fst).Nodup := by
    simpa [FrontCopyReplay.decode,GroupedRequestMachine.decorate,List.map_map,Function.comp_def] using ReachableNodeIds.of_wellFormed wf
  have bare : erase (FrontCopyReplay.decode r) = r.net := GroupedRequestMachine.erase_decorate ..
  have equal : ∀ n, RootRequestAgreement.Queried (erase (FrontCopyReplay.decode r)) n →
      GroupedStackOrder.keyAt (FrontCopyReplay.decode r) n = (keyAt r n).map id := by
    intro n look
    simpa only [Option.map_id_fun] using FrontCopyFanHistory.queried closed pre (bare ▸ look)
  rw [GroupedKeyedObservation.representative _ ids]
  simpa only [bare,atFuel] using RootRequestAgreement.read_eq (FrontCopyReplay.decode r) (keyAt r) id
    Function.injective_id equal k [] (fun _ => []) (fun _ => []) (.pin 0) (fun _ => rfl)

theorem fan_read_iff (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    fanObservation.denotes r v ↔ FrontCopyRefinement.observation.denotes r v := by
  symm
  change RetainedRoot.atRoot (graphOf (erase (FrontCopyReplay.decode r))) _ _ ↔ _
  have bare : erase (FrontCopyReplay.decode r) = r.net := GroupedRequestMachine.erase_decorate ..
  rw [bare]
  cases h : Readback.graphRoot? (graphOf r.net) <;>
    simp [fanObservation,RetainedRoot.atRoot,h,GroupedKeyedObservation.Reads,finite_read closed pre]

theorem terminal_normal (closed : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) (read : fanObservation.denotes r v) :
    v.normal = true := by
  change RetainedRoot.atRoot (graphOf r.net) (fun w => ∃ k, atFuel r k = some w) v at read
  cases h : Readback.graphRoot? (graphOf r.net) with
  | some w =>
    have eq : w = v := by simpa [RetainedRoot.atRoot,h] using read
    exact DemandPhase.terminal_normal closed run halt
      ((Readback.graphRoot_spec (graphOf r.net) v).2 (eq ▸ h))
  | none =>
    obtain ⟨k,hit⟩ : ∃ k, atFuel r k = some v := by simpa [RetainedRoot.atRoot,h] using read
    obtain ⟨phase⟩ := DemandPhase.reachable closed run
    exact KeyedTerminalNormal.normal_of_hot phase ((ref_terminal_iff o r).mp halt) phase.pin hit

end S8S10.PortOrigin.FrontCopyTerminal
