import S8S10.FrozenBinderWitness
import S8S10.FrozenEighthResiduals
import S8S10.CertifiedBookkeepingSpec

namespace S8S10.PortOrigin.FrozenBinderSchedules

open TwoCommReadbackExample (source closed numeral)
open LampingFrozenAdmission (seed)
open FrozenBinderWitness (fs sites event rows count)
open BinderSocketReports (computed)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires)
open Schedule (Steps MaximalRun Unlabelled)
open ProducerBindingTransport (key)

abbrev checked := Fires (reader computed) source

theorem certificate : TerminalReportTables.Certificate computed allLAPP source fs FrozenBinderWitness.stop := by
  refine ⟨FrozenBinderWitness.raw,FrozenBinderWitness.endpoint.2.1,?_⟩
  intro c mem
  obtain ⟨j,within,eq⟩ := List.mem_iff_getElem.mp (show c ∈ sites from mem)
  let i : Fin 18 := ⟨j,by simpa only [count] using within⟩
  have ident : event i = c := eq
  subst c
  exact ⟨⟨FrozenBinderWitness.id i,FrozenBinderWitness.named i,rows i,⟨_,FrozenBinderWitness.witnessed i⟩,
    fun _ _ => FrozenBinderWitness.determined i,FrozenBinderWitness.records i⟩⟩

theorem waiting (pre : Steps (Unlabelled checked) k seed r) (live : HistoryOracle.LiveFan r p n) :
    ∃ i : Fin 18, key r p n = some (FrozenBinderWitness.id i) ∧
      (∃ xs, reader computed source r p n xs (rows i)) ∧
      (∀ xs w, reader computed source r p n xs w → w = rows i) ∧
      ∀ d, SourceTableSemantics.Justifies (reader computed) source r p n d ↔ d = (event i).answer := by
  obtain ⟨c,mem,tab,here,exist,unique,bits⟩ := certificate.waiting closed pre live
  obtain ⟨j,within,eq⟩ := List.mem_iff_getElem.mp (show c ∈ sites from mem)
  let i : Fin 18 := ⟨j,by simpa only [count] using within⟩
  have ident : event i = c := eq
  subst c
  have sameName := Option.some.inj (tab.named.symm.trans (FrozenBinderWitness.named i))
  obtain ⟨_,rd⟩ := tab.exists_script
  have sameRows : tab.rows = rows i := FrozenBinderWitness.determined i (sameName ▸ rd)
  exact ⟨i,sameName ▸ here,sameRows ▸ exist,sameRows ▸ unique,bits⟩

/-- Identify the historical two-graph proof inside the all-schedules
    table. In the following contact the two axes vary independently. -/
theorem eighth_ninth :
    rows 7 = FrozenEighthResiduals.data_.pins.cells ∧
    (∀ i j, (rows 8 i j).map List.length = some ((if i then 2 else 1) * (if j then 2 else 1))) ∧
    BindingChoice.select (rows 7) = some true ∧ BindingChoice.select (rows 8) = some false := by
  have name : FrozenBinderWitness.id 7 = FrozenInputWindowFrontier.producer 7 := by decide +kernel
  have test : SourceSocketPins.check source FrozenEighthResiduals.data_.pins [[]] [.body] = true := by decide +kernel
  have pins : BinderSocketReports.decoder true source FrozenBinderWitness.g (FrozenBinderWitness.id 7) = some FrozenEighthResiduals.data_.pins :=
    by rw [name]; exact FrozenEighthResiduals.physical_key
  have obs := (BinderSocketReports.reports_iff closed).mpr (Or.inr (Or.inr (Or.inl
    ⟨_,pins,SourceSocketPins.witnessed (pre := [[]]) (cut := [.body]) test⟩)))
  refine ⟨(FrozenBinderWitness.determined 7 obs).symm,fun i j => ?_,?_,?_⟩
  · cases i <;> cases j <;> decide +kernel
  · exact (FrozenBinderWitness.records 7).trans (by decide +kernel)
  · exact (FrozenBinderWitness.records 8).trans (by decide +kernel)

theorem driver : ∃ r, ReferenceDriver.finish? (SourceReportSchedules.completion computed) 89 seed = some r ∧
    Readback.graphRoot? (graphOf r.net) = some (numeral 9) := by
  obtain ⟨r,found,eq⟩ := certificate.decisions.driver closed
  exact ⟨r,FrozenBinderWitness.endpoint.1 ▸ found,by rw [eq]; exact FrozenBinderWitness.endpoint.2.2⟩

theorem every_maximal (run : MaximalRun (Unlabelled checked) seed out) :
    ∃ r, out = some (89,r) ∧ Readback.graphRoot? (graphOf r.net) = some (numeral 9) ∧
      ∀ v, (Readback.graphRoot? (graphOf r.net) = some v ↔ LampingProjection.LampingResult source v) := by
  obtain ⟨r,finish,eq⟩ := certificate.decisions.maximal closed run
  have end_ := FrozenBinderWitness.endpoint
  -- The ordinary root is available on this uncoloured terminal graph.
  refine ⟨r,end_.1 ▸ finish,?_,?_⟩
  · rw [eq]; exact end_.2.2
  · intro v
    rw [eq,end_.2.2,LampingProjection.lampingResult_iff closed,Option.some.injEq]
    exact ⟨fun h => h ▸ TwoCommReadbackExample.normalizes,fun h => TwoCommReadbackExample.normalizes.unique h⟩

end S8S10.PortOrigin.FrozenBinderSchedules
