import S8S10.ForkChainSpec
import S8S10.FrontCopyPrefixRead

namespace S8S10.PortOrigin.ForkChainReplay

open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (machine)
open GroupedReferenceProjection (charge)
open Schedule (Steps Trace)

/-- The frame fixes the two physical principals, the rule and its target
    before any provider, fallback or continuation is chosen. A supplied
    physical suffix with no fan/fan commitment replays at precisely the
    same charges and has the same ambient read at every fuel. -/
theorem after_ann (closed : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (hit : ForkChainMeeting.locate r p n = some m) :
    ∃ f u, f.positiveId = p ∧ f.negativeId = n ∧ f.action = actionOf .dupPos .dupNeg true ∧
      RefFire compareRequests r f u ∧
      FrontCopyFanRefinement.Site r (graphOf (FrontCopyReplay.decode r)) (charge f) (graphOf (FrontCopyReplay.decode u)) f ∧
      Fire machine (graphOf (FrontCopyReplay.decode r)) (charge f) (graphOf (FrontCopyReplay.decode u)) ∧
      ∀ (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) {cs target},
        Trace (Fire machine) cs (graphOf (FrontCopyReplay.decode u)) target →
        FirstCommPhysicalPrefixes.NoMeeting cs →
        ∃ fs v, Trace (RefFire (ForkChainSpec.oracle provide fallback)) (f :: fs) r v ∧
          cs = fs.map charge ∧ graphOf (FrontCopyReplay.decode v) = target ∧
          (∀ fuel, FrontCopyTerminal.atFuel v fuel = GroupedKeyedObservation.atFuel target fuel) ∧
          (∀ fuel, AmbientCopyObservation.atFuel (graphOf (FrontCopyReplay.decode v)) fuel =
            AmbientCopyObservation.atFuel target fuel) ∧
          ∀ term, AmbientCopySpec.reference.denotes v term ↔ AmbientCopySpec.physical target term := by
  obtain ⟨_,_,_,_,live,_⟩ := ForkChainMeeting.located closed pre hit
  obtain ⟨source,bit⟩ := ForkChainMeeting.classified closed pre hit
  obtain ⟨rhs,chosen⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total .dupPos .dupNeg rfl rfl (compareRequests r p n))
  have edge := RefFire.fire (oracle := compareRequests) live chosen
  obtain ⟨_,run,_⟩ := pre.labels
  obtain ⟨_,g,_,_,rel⟩ := FrontCopyFanRefinement.refinement.replayTrace run
    (FrontCopyFanRefinement.refinement.initial A t closed)
  have enabled := FrontCopyAvailability.enabled_total g (FrontCopyReplay.decode r) rel.1.2
  have raw := (FrontCopyFanRefinement.fire_iff closed pre).mp edge
  obtain ⟨a,b,patch,active,rule,commit,after⟩ := FrontCopyReplay.native_occurrence raw enabled
  refine ⟨_,_,rfl,rfl,congrArg (actionOf .dupPos .dupNeg) bit,edge,?_,
    FrontCopyReplay.native_step raw enabled,?_⟩
  · exact ⟨FrontCopyReplay.decode r,a,b,patch,rfl,GroupedRequestMachine.erase_decorate ..,rfl,active,rule,commit,
      by simp [charge,commit,noManagers],congrArg graphOf after.symm⟩
  intro provide fallback cs target path quiet
  let o := ForkChainSpec.oracle provide fallback
  have agrees : o r p n = compareRequests r p n :=
    (ForkChainSpec.oracle_of_supported provide closed pre (Or.inr ((ForkChainSpec.chain_iff closed pre).mp source))).trans bit.symm
  have fire := RefFire.fire (oracle := o) live (agrees.symm ▸ chosen)
  obtain ⟨fs,v,tail,paid,rep,bounded,_⟩ := FrontCopyPrefixRead.lift closed (pre.snoc ⟨_,edge⟩) path
  have off (e) (mem : e ∈ fs) : e.action.pairing = none :=
    quiet (charge e) (paid ▸ List.mem_map_of_mem (f := charge) mem)
  refine ⟨fs,v,.cons ?_ (FixedReference.switch_trace tail off o),paid,rep,bounded,
    fun _ => congrArg (fun g => AmbientCopyObservation.atFuel g _) rep,fun _ => rep ▸ Iff.rfl⟩
  simpa only [frameOf,agrees] using fire

end S8S10.PortOrigin.ForkChainReplay
