import S8S10.LampingReadingAudit
import S8S10.LampingRepeatedReference
import S8S10.NestedLampingFamily
import S8S10.CreatedCutLinearBindings
import S8S10.LampingPartialCrossing

namespace S8S10.PortOrigin.LampingReadingExamples

open Lamping
open LampingContactReadings (Observed Allows)
open LampingPrefixObservation (AtContact Forces)
open LampingReadingSpec (Determines PermittedFire)
open ProducerBindingTransport (key)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Unlabelled MaximalRun)

private theorem actual (ct : t.Closed) (pre : Steps (Unlabelled (PermittedFire t)) k (refInit A t) r) :
    ∃ o, Steps (RefStep o) k (refInit A t) r := by
  obtain ⟨fs,tr,rfl⟩ := pre.labels
  obtain ⟨prefer,path⟩ := LampingReadingSpec.realize_trace ct tr
  exact ⟨_,path.steps⟩

private theorem from_forces (ct : t.Closed)
    (all : ∀ xs, Observed t r p n xs ↔ LampingPrefixMeaning.ReferenceTable t r p n xs)
    (force : Forces t r p n d) : ∀ e, Allows t r p n e ↔ e = d := by
  obtain ⟨⟨xs,marks,seen⟩,unique⟩ := force
  refine fun e => ⟨fun fit => LampingPrefixMeaning.unique_of_select (unique xs marks seen)
    (fit xs ((all xs).mpr (seen.reference ct))),?_⟩
  rintro rfl ys h
  obtain ⟨ms,read⟩ := (LampingPrefixMeaning.referenceTable_iff ct).mp ((all ys).mp h)
  exact LampingPrefixMeaning.fits_of_select (unique ys ms read)

/-- Every source reading for the open crossing has the same four lexical
    edges and the same four parent bindings. Quantification includes every
    permitted schedule exposing that first contact. -/
theorem open_crossing (pre : Steps (Unlabelled (PermittedFire Source.openSource)) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (live : HistoryOracle.LiveFan r p n) :
    (∀ e, Allows Source.openSource r p n e ↔ e = false) ∧
    ∀ xs, Observed Source.openSource r p n xs ↔
      xs = LampingContactPrefixes.Open.coords ∧ ∃ marks, AtContact Source.openSource r p n xs marks ∧
        ∀ ys other, AtContact Source.openSource r p n ys other → other = marks := by
  obtain ⟨o,path⟩ := actual OpenPlacementResult.closed pre
  have named := OpenLampingPinHistories.named_at_first path first live
  have all (xs) := LampingContactReadings.only_producers (t := Source.openSource) (xs := xs) named
    (by rw [RefState.initialNet_of_steps path]; decide +kernel) (by decide +kernel)
  refine ⟨from_forces OpenPlacementResult.closed all ((LampingContactPrefixes.Open.forces_comm path first live).mpr rfl),?_⟩
  intro xs
  rw [all,LampingPrefixMeaning.referenceTable_iff OpenPlacementResult.closed]
  constructor
  · rintro ⟨ms,read⟩
    have facts := (LampingContactPrefixes.Open.first path first live).mp read
    exact ⟨facts.1,ms,read,fun _ _ other =>
      ((LampingContactPrefixes.Open.first path first live).mp other).2.trans facts.2.symm⟩
  · rintro ⟨_,ms,hit,_⟩
    exact ⟨ms,hit⟩

/-- The two dynamic calls have distinct parent tables. Each call permits
    two coordinate layouts as source betas move its binder. -/
theorem repeated_call (pre : Steps (Unlabelled (PermittedFire RepeatedSource.source)) k RepeatedTrace.initial r)
    (named : key r p n = some (LampingContactPrefixes.Repeated.key c)) :
    (∀ e, Allows RepeatedSource.source r p n e ↔ e = true) ∧
    ∀ xs, Observed RepeatedSource.source r p n xs ↔
      AtContact RepeatedSource.source r p n xs (LampingContactPrefixes.Repeated.origins c) ∧
      (∀ other, AtContact RepeatedSource.source r p n xs other → other = LampingContactPrefixes.Repeated.origins c) := by
  obtain ⟨o,path⟩ := actual RepeatedCoverageFrontier.closed pre
  have all (xs) := LampingContactReadings.only_producers (t := RepeatedSource.source) (xs := xs) named
    (by rw [RefState.initialNet_of_steps path]; cases c <;> decide +kernel) (by decide +kernel)
  refine ⟨from_forces RepeatedCoverageFrontier.closed all ((LampingContactPrefixes.Repeated.forces_ann path named).mpr rfl),?_⟩
  intro xs
  rw [all,LampingPrefixMeaning.referenceTable_iff RepeatedCoverageFrontier.closed]
  have same {ms} (hit : AtContact RepeatedSource.source r p n xs ms) :=
    ((LampingContactPrefixes.Repeated.contact path named).mp hit).2
  exact ⟨fun ⟨ms,h⟩ => ⟨same h ▸ h,fun _ => same⟩,fun h => ⟨_,h.1⟩⟩

def nestedKey := (key NestedLampingFamily.encounter 22 9).get (by decide +kernel)

/-- The early crossing in D (λz.D z), D = λa.a a, is decided before
    every normalization question. This closed source has no beta NF. -/
theorem divergent_crossing (pre : Steps (RefStep o) k
    (refInit (fun p => p.isEmpty) NestedLampingFamily.source) r)
    (named : key r p n = some nestedKey) :
    (∀ v, ¬ NestedLampingFamily.source.NormalFormOf v) ∧
      ∀ d, Allows NestedLampingFamily.source r p n d ↔ d = false := by
  refine ⟨NestedLampingFamily.diverges,LampingReadingAudit.exact_choice (scripts := [[]]) (fuel := 2)
    NestedLampingFamily.source_closed (fun ps mem => ?_) named ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,.nil _,.nil _,rfl⟩
  · rw [RefState.initialNet_of_steps pre]
    decide +kernel

private theorem before_fan (pre : Steps (RefStep o) k (refInit A t) r)
    (nonfan : r.past.all (fun f => f.action.pairing.isNone) = true) :
    Steps (Unlabelled (PermittedFire t)) k (refInit A t) r := by
  obtain ⟨fs,tr,rfl⟩ := pre.labels
  have off : ∀ f ∈ fs, f.action.pairing = none := by
    have hist := FixedReference.past_of_trace tr
    intro f mem
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp nonfan f
      (hist ▸ List.mem_append_left _ (List.mem_reverse.mpr mem)))
  have aux {r s fs} (path : Trace (RefFire o) fs r s)
      (silent : ∀ f ∈ fs, f.action.pairing = none) : Trace (PermittedFire t) fs r s := by
    induction path with
    | nil => exact .nil
    | cons edge _ after =>
      refine .cons ⟨⟨_,edge⟩,fun d answer => ?_⟩ (after (fun f mem => silent f (.tail _ mem)))
      rw [silent _ (.head _)] at answer
      contradiction
  exact (aux tr off).steps

theorem divergent_occurs : ∃ k r p n, Steps (Unlabelled (PermittedFire NestedLampingFamily.source)) k
    (refInit (fun p => p.isEmpty) NestedLampingFamily.source) r ∧ HistoryOracle.LiveFan r p n ∧
    (∀ d, Allows NestedLampingFamily.source r p n d ↔ d = false) := by
  exact ⟨_,_,22,9,before_fan (NestedLampingFamily.reached compareRequests) (by decide +kernel),
    (NestedLampingFamily.contact compareRequests).1,
    (divergent_crossing (NestedLampingFamily.reached compareRequests) ((Option.some_get _).symm)).2⟩

theorem erasure_reached : ∃ k, Steps (Unlabelled (PermittedFire LampingPartialCrossing.term)) k
    (refInit Source.openPlace LampingPartialCrossing.term) LampingPartialCrossing.first.state := by
  obtain ⟨k,pre⟩ := LampingPartialCrossing.reached.1
  exact ⟨k,before_fan pre (by decide +kernel)⟩

/-- A single observation made after one source use has been erased supplies
    the deciding off-diagonal. A positive witness before erasure is not
    required, and every other legal source reading still has to fit. -/
theorem after_erasure
    (pre : Steps (Unlabelled (PermittedFire LampingPartialCrossing.term)) k (refInit Source.openPlace LampingPartialCrossing.term) r)
    (same : ProducerBindingTransport.Same r p n LampingPartialCrossing.first.state
      LampingPartialCrossing.first.positive LampingPartialCrossing.first.negative) :
    Observed LampingPartialCrossing.term r p n LampingPartialCrossing.cells ∧
    BindingChoice.select LampingPartialCrossing.cells = none ∧
    (∀ d, Allows LampingPartialCrossing.term r p n d ↔ d = false) := by
  let t := LampingPartialCrossing.term
  let old := LampingPartialCrossing.first
  let pair := (key old.state old.positive old.negative).get (by decide +kernel)
  have id : key old.state old.positive old.negative = some pair := (Option.some_get _).symm
  have ct : t.Closed := (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)
  obtain ⟨o,path⟩ := actual ct pre
  obtain ⟨j,prior⟩ := LampingPartialCrossing.reached.1
  have eq := LampingContactReadings.observed_at_same path prior same
  have row := LampingContactReadings.of_reference LampingPartialCrossing.first_partial.1
  refine ⟨by rw [eq]; exact row,by decide +kernel,?_⟩
  obtain ⟨_,named,original⟩ := same
  have site : key r p n = some pair := named.trans (original.symm.trans id)
  let cut : Source.Addr := [.fn,.body,.body,.arg]
  let after_ := (FiniteSourceHistory.step (FiniteSourceHistory.initial t) cut).get (by decide +kernel)
  have beta := LampingProjection.beta_at (show FiniteSourceHistory.step (FiniteSourceHistory.initial t) cut = some after_
    from (Option.some_get _).symm)
  rw [FiniteSourceHistory.initial_erase] at beta
  refine LampingReadingAudit.exact_choice (fuel := 4) (scripts := [[cut.map LampingProjection.direction]]) ct ?_ site ?_
  · intro ps mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,.single (Lambda.singleContraction beta),.step (.nil _) (LampingProjection.initial_family beta),rfl⟩
  · rw [RefState.initialNet_of_steps path]
    decide +kernel

private abbrev createdSeed := refInit OpenLampingSockets.place CreatedCutSocketExample.term

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem created_rigid : Determines CreatedCutSocketExample.term createdSeed compareRequests := by
  intro k r p n pre live
  have legal : ∀ ps ∈ ([[[.fn]]] : List (List Lambda.Path)), LampingContactAudit.Legal CreatedCutSocketExample.term ps := by
    intro ps h
    obtain rfl := List.mem_singleton.mp h
    exact CreatedCutSocketExample.identity_prefix
  have base := RefState.initialNet_of_steps pre
  have decideAt {pair d} (id : key r p n = some pair) (bit : LampingReadingAudit.check
      CreatedCutSocketExample.term createdSeed.net pair 7 [[[.fn]]] = some d) :
      ∀ e, Allows CreatedCutSocketExample.term r p n e ↔ e = d :=
    LampingReadingAudit.exact_choice CreatedCutSocketExample.closed legal id (by rw [base]; exact bit)
  obtain ⟨c,named,_⟩ | ⟨b,named,_⟩ := CreatedCutSocketExample.all_contacts pre live
  · have law := decideAt (d := true) named (by cases c <;> decide +kernel)
    have same := LampingContactReadings.agrees_with_verdict (CreatedCutLinearBindings.all_contacts pre live) ((law true).mpr rfl)
    rwa [← same]
  · have law := decideAt (d := b) named (by cases b <;> decide +kernel)
    have same := LampingContactReadings.agrees_with_verdict (CreatedCutLinearBindings.all_contacts pre live) ((law b).mpr rfl)
    rwa [← same]

end S8S10.PortOrigin.LampingReadingExamples
