import S8S10.RepeatedBinaryPin
import S8S10.RepeatedNextPhysicalRead

namespace S8S10.PortOrigin.RepeatedBinaryPhysical

open GroupedRequestMachine (Record)
open Schedule (Trace)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (machine)
open RepeatedSource (source)
open RepeatedTrace (initial placement)
open RepeatedCoverageFrontier (closed)
open GroupedReferenceProjection (charge)
open RepeatedNextPhysicalInterval (pairing)
open RepeatedBinaryPin (lookup)
open RepeatedAllScheduleContacts (donor)

/-- The scheduler supplies a real fan firing. Recover its binary stamp by
    local writes and look up its site using the two resident principal
    records. The lookup preserves all source observations, and the real
    patch itself needs no additional bit. -/
theorem crossing (before : Trace (Fire machine) cs
    (graphOf (GroupedRequestMachine.init placement source)) g)
    (event : Fire machine g c h) (fan : (pairing c).isSome = true) :
    ∃ fs r f u store pos neg side i,
      Trace (RefFire compareRequests) fs initial r ∧ cs = fs.map charge ∧ graphOf (FrontCopyReplay.decode r) = g ∧
      RefFire compareRequests r f u ∧ c = charge f ∧ graphOf (FrontCopyReplay.decode u) = h ∧
      ActiveAt (cellSignature Record Empty) (FrontCopyReplay.decode r) f.positiveId f.negativeId
        (.core .dupPos pos) (.core .dupNeg neg) ∧
      Trace RepeatedBinaryPin.Writes fs RepeatedBinaryPin.blank store ∧ (f.positiveId,Tag.dupPos,side) ∈ store ∧
      lookup (pos,neg,side) = some i ∧
      (∀ {R}, SourceTableSemantics.Compatible R → ∀ xs table,
        R source r f.positiveId f.negativeId xs table ↔ R source (donor i).state (donor i).positive (donor i).negative xs table) ∧
      ∃ xs table, xs.length ≤ 1 ∧ ExtendedSourceMachine.Read source r f.positiveId f.negativeId xs table ∧
        BindingChoice.select table = pairing c ∧ pairing c = some ((GroupedRequestOrigins.decision .dupPos .dupNeg pos neg).getD false) := by
  have seed := FrontCopyReplay.decode_initial placement closed
  obtain ⟨fs,r,tr,fees,rep,_,_⟩ := FrontCopyPrefixRead.lift (A := placement) closed (.nil (s := initial))
    ((congrArg graphOf seed).symm ▸ before)
  have wf : (FrontCopyReplay.decode r).WellFormed (cellSignature Record Empty) [.neg] := by
    change (GroupedRequestMachine.decorate r.net _).wellFormedB _ _ = true
    rw [GroupedRequestMachine.decorate_wellFormed]
    exact reference_compiled_wellFormed closed tr.steps
  obtain ⟨f,u,old,paid,last⟩ := FrontCopyReplay.physical_step wf (rep ▸ event)
  have edge := (FrontCopyFanRefinement.fire_iff closed tr.steps).mpr old
  obtain ⟨d,atFan⟩ := Option.isSome_iff_exists.mp (show f.action.pairing.isSome = true by simpa [paid,charge] using fan)
  have live := SourcePrefixReplay.fan_active edge atFan
  have tagged := RepeatedBinaryPin.executes tr
  have pin := (RepeatedBinaryPin.stored tr live tagged).mpr rfl
  obtain ⟨i,picked,allReads⟩ := RepeatedBinaryPin.lookup_source tr live tagged pin
  obtain ⟨xs,table,bound,read,select,_⟩ := RepeatedBinaryPin.decision_without_bit tr live

  have actual : pairing c = some (FrontCopyReplay.oracle r f.positiveId f.negativeId) := by
    rw [paid]
    exact atFan.trans (congrArg some ((SourceTableReference.recorded edge atFan).symm.trans
      (FrontCopyFanHistory.compare_eq closed tr.steps live)))
  refine ⟨fs,r,f,u,_,_,_,_,i,tr,fees,rep,edge,paid,last,?_,tagged,pin,picked,allReads,
    xs,table,bound,read,select.trans actual.symm,actual⟩
  exact ⟨live.1,List.mem_map.mpr ⟨_,live.2.1,rfl⟩,List.mem_map.mpr ⟨_,live.2.2.1,rfl⟩,live.2.2.2⟩

end S8S10.PortOrigin.RepeatedBinaryPhysical
