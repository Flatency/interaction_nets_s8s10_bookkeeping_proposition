import S8S10.AmbientHistoryObserver
import S8S10.SourceTableProofObligations

namespace S8S10.PortOrigin.AmbientHistorySpecification

open SourceTableSemantics (Compatible Fires)
open SourceTableReference (Coherent paired answer)
open SourceTableProblem (Coverage Sound FrozenComplete)
open FrontCopyObserverSpec (Agreement)
open SourceTableProofObligations (DriverCost)
open SourceTableDriverCriterion (DriverSound)
open SourceTableCopyHorizon (stage)

private theorem transfer (ok : Compatible R) (a : Agreement physical first)
    (b : Agreement physical second) (ct : t.Closed)
    (path : Schedule.Trace (Fires R t) fs (refInit A t) r) (stop : ReferenceCertificate.stopped r.net = true) :
    first.denotes r v → second.denotes r v := by
  have pre := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp path).1.steps
  have halt := (ReferenceCertificate.stopped_iff FrontCopyFanHistory.compareRequests r).mp stop
  exact ((a ct pre halt v).symm.trans (b ct pre halt v)).mp

/-- Two reference readers that agree with one physical observer on
    reachable halts have the same source and cost obligations. -/
theorem replace_observer (ok : Compatible R) (cons : Coherent R) (cov : Coverage R)
    (a : Agreement physical first) (b : Agreement physical second) :
    MeetsSpec (paired R) (SourcePrefixReplay.completeWith (answer R) fallback)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation physical F first →
    MeetsSpec (paired R) (SourcePrefixReplay.completeWith (answer R) fallback)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation physical F second := by
  intro spec
  obtain ⟨sound,frozen,paid⟩ := (SourceTableProblem.front_meets_iff ok cons cov a).mp spec
  apply (SourceTableProblem.front_meets_iff ok cons cov b).mpr
  refine ⟨?_,?_,paid⟩
  · intro A t fs r ct path stop
    obtain ⟨v,seen,nf⟩ := sound ct path stop
    exact ⟨v,transfer ok a b ct path stop seen,nf⟩
  · intro t v ct nf
    obtain ⟨fs,r,path,stop,seen⟩ := frozen ct nf
    exact ⟨fs,r,path,stop,transfer ok a b ct path stop seen⟩

/-- The public problem may use the reader that walks native ports and looks
    up producing histories. Its outstanding source obligations and the
    parameterized work bound are exactly the original ones. -/
theorem criterion (s : SourceTableSearch.Search R) (ok : Compatible R) (cons : Coherent R)
    (fallback : Oracle) (F : Cost.Bound) :
    (Coverage R ∧ MeetsSpec (paired R) (SourcePrefixReplay.completeWith (answer R) fallback)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical F
        AmbientHistoryRead.reference) ↔
    (∀ {t}, t.Closed → ∀ A h, ∃ m, s.checkpoint A t h m = true) ∧
    (∀ {t}, t.Closed → ∀ A, DriverSound A t) ∧
    (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) → ∃ b, ∀ h,
      AffinePotential.copies ((stage allLAPP t h).frames.map Frame.action) ≤ b) ∧ DriverCost F := by
  rw [← SourceTableProofObligations.meets_and_coverage_iff s ok cons fallback F]
  exact ⟨fun ⟨cov,met⟩ => ⟨cov,replace_observer ok cons cov AmbientHistoryRead.observer_agreement
      AmbientCopySpec.agreement met⟩,
    fun ⟨cov,met⟩ => ⟨cov,replace_observer ok cons cov AmbientCopySpec.agreement
      AmbientHistoryRead.observer_agreement met⟩⟩

end S8S10.PortOrigin.AmbientHistorySpecification
