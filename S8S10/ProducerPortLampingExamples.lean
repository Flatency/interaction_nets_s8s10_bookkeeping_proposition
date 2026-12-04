import S8S10.ProducerPortFamilyExamples
import S8S10.CompletePortLampingExamples

namespace S8S10.PortOrigin.ProducerPortLampingExamples

open LampingProjection (encode FamilyAccess)
open CompletePortLampingExamples (repeatTable openTable)
open ProducerPortFamilyExamples (open_first_reports repeat_reports)
open ProducerPortFamilies (reports)
open CompleteKeyReference (reader)
open Schedule (Steps)
open BindingChoice (binding select)

private theorem support (pick : select w = some b) (i j : Bool) :
    binding w i j ↔ Patch.supports b i j = true :=
  ((((BindingChoice.select_eq_some_iff w b).mp pick).2 b).mpr rfl i j).symm

/-- One actual graph checkpoint for all exposing native schedules and all
    legal source scripts that expose rows, including staggered source cuts. -/
theorem open_graph :
    ∃ before after_, FamilyAccess (encode Source.openSource) (encode OpenLampingFamily.afterOuter.erase)
      (encode Source.developed) [OpenLampingFamily.copies false,OpenLampingFamily.copies true] before after_ ∧
      ∀ {o len r p n}, Steps (RefStep o) len Trace.openStart r → Trace.NoEarlierFan r → HistoryOracle.LiveFan r p n →
        ∃ obs, openCut r p n = some obs ∧ ∀ xs w, reader reports Source.openSource r p n xs w →
          ∀ i j, binding w i j ↔ binding (openTable after_ obs) i j := by
  obtain ⟨before,after_,stage,atGraph⟩ := CompletePortLampingExamples.open_first
  refine ⟨before,after_,stage,?_⟩
  intro o len r p n pre first live
  obtain ⟨obs,found,_,pick⟩ := atGraph pre first live
  refine ⟨obs,found,fun xs w hit i j => ?_⟩
  have chose := BinaryCopyExamples.open_select ((open_first_reports pre first live).mp hit)
  exact (support chose i j).trans (support pick i j).symm

/-- Test the binder end from one native schedule against the variable end
    from another. Different dynamic calls give four observed empty cells.
    For the same call the graph agrees with every reported source binding
    at the level of cell occupancy, even across differently ordered cuts. -/
theorem repeated_graph :
    ∃ before after_, FamilyAccess (encode RepeatedSource.source) (encode RepeatedSource.afterOuter.erase)
      (encode RepeatedLampingFamily.developed.erase) [RepeatedLampingFamily.cut false,RepeatedLampingFamily.cut true]
      before after_ ∧ ∀ {o len r p n c q steps s a b d}, Steps (RefStep o) len RepeatedTrace.initial r →
        CompleteRepeatedCalls.Named r p n c → Steps (RefStep q) steps RepeatedTrace.initial s →
        CompleteRepeatedCalls.Named s a b d → ∀ xs w, reader reports RepeatedSource.source r p n xs w →
        (∀ i j, binding (repeatTable after_ r p s b) i j ↔ c = d ∧ binding w i j) ∧
        (c ≠ d → ∀ i j, repeatTable after_ r p s b i j = some []) := by
  obtain ⟨before,after_,stage,atGraph⟩ := CompletePortLampingExamples.repeated
  refine ⟨before,after_,stage,?_⟩
  intro o len r p n c q steps s a b d left pos right neg xs w hit
  obtain ⟨geometry,_,separate⟩ := atGraph left pos right neg
  have chose := BinaryCopyExamples.repeated_select c ((repeat_reports left pos).mp hit)
  refine ⟨fun i j => (geometry i j).trans (and_congr_right fun _ => ?_),fun apart => (separate apart).1⟩
  simpa only [Patch.supports_ann,beq_iff_eq] using (support chose i j).symm

end S8S10.PortOrigin.ProducerPortLampingExamples
