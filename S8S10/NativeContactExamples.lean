import S8S10.NativeContactReadings
import S8S10.LampingContactPrefixes

namespace S8S10.PortOrigin.NativeContactExamples

open Lamping
open NativeContactReadings (atContact atContact_iff permitted_steps)
open LampingContactAudit (Legal)
open LampingReadingSpec (PermittedFire)
open Schedule (Steps Unlabelled)
open LampingContactPrefixes

/-- Every permitted prefix exposing the open crossing admits a finite
    native scan. All legal scripts which return a report give the four
    expected lexical wires and the COMM decision at every placement. -/
theorem open_crossing (pre : Steps (Unlabelled (PermittedFire Source.openSource)) k Trace.openStart r)
    (early : Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) (A : Placement) :
    (∃ ps marks, Legal Source.openSource ps ∧ atContact A Source.openSource r p n ps = some (Open.coords,marks)) ∧
    ∀ {ps xs marks}, Legal Source.openSource ps → atContact A Source.openSource r p n ps = some (xs,marks) →
      xs = Open.coords ∧ BindingChoice.select xs = some false := by
  obtain ⟨_,path⟩ := permitted_steps OpenPlacementResult.closed pre
  obtain ⟨⟨xs,marks,report⟩,choice⟩ := (Open.forces_comm path early live).mpr rfl
  obtain ⟨rfl,_⟩ := (Open.first path early live).mp report
  obtain ⟨ps,legal,seen⟩ := (atContact_iff OpenPlacementResult.closed A).mpr report
  refine ⟨⟨ps,marks,legal,seen⟩,?_⟩
  intro ps ys parents valid hit
  have read := (atContact_iff OpenPlacementResult.closed A).mp ⟨ps,valid,hit⟩
  exact ⟨((Open.first path early live).mp read).1,choice _ _ read⟩

/-- The two possible residual layouts occur and give identical parent
    bindings for this call. Both are scanned from the graph. The call
    identity and the decision are independent of the chosen script. -/
theorem repeated_call (pre : Steps (Unlabelled (PermittedFire RepeatedSource.source)) k RepeatedTrace.initial r)
    (named : ProducerBindingTransport.key r p n = some (Repeated.key c)) (A : Placement) :
    let scan := atContact A RepeatedSource.source r p n
    (∃ first, Legal RepeatedSource.source first ∧
      scan first = some (Repeated.coords (RepeatedLocalHistory.underLambda c),Repeated.origins c)) ∧
    (∃ second, Legal RepeatedSource.source second ∧
      scan second = some (Repeated.coords (RepeatedSource.innerAfter c),Repeated.origins c)) ∧
    ∀ {ps xs marks}, Legal RepeatedSource.source ps → scan ps = some (xs,marks) →
      marks = Repeated.origins c ∧
      (xs = Repeated.coords (RepeatedLocalHistory.underLambda c) ∨ xs = Repeated.coords (RepeatedSource.innerAfter c)) ∧
      BindingChoice.select xs = some true := by
  dsimp only
  obtain ⟨_,path⟩ := permitted_steps RepeatedCoverageFrontier.closed pre
  obtain ⟨first,second⟩ := Repeated.both (RefState.initialNet_of_steps path) named
  refine ⟨(atContact_iff RepeatedCoverageFrontier.closed A).mpr first,
    (atContact_iff RepeatedCoverageFrontier.closed A).mpr second,?_⟩
  intro ps xs marks legal hit
  have report := (atContact_iff RepeatedCoverageFrontier.closed A).mp ⟨ps,legal,hit⟩
  have layout := (Repeated.contact path named).mp report
  exact ⟨layout.2,layout.1,((Repeated.forces_ann path named).mpr rfl).2 _ _ report⟩

end S8S10.PortOrigin.NativeContactExamples
