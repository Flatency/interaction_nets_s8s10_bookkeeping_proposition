import S8S10.LampingCommonCutReader
import S8S10.LampingRepeatedReference
import S8S10.LampingRepeatedWindowAudit
import S8S10.LampingOpenContactAudit
import S8S10.SourceAllowedRuns

namespace S8S10.PortOrigin.LampingSourceTableCoverage

open Lamping
open LampingSourceTableReader (reader justifies_iff)
open LampingReferencePaths (SourceView)
open SourceTableSemantics (Fires Justifies)
open Schedule (Steps Trace MaximalRun Unlabelled)
open RepeatedCoverageFrontier (closed)
open RepeatedSource (source)
open RepeatedAllScheduleContacts (producer)
open LampingContactPrefixes.Repeated (graph)
open FrontCopyFanHistory (compareRequests)

private theorem promote {t : Term} (ct : t.Closed)
    (found : LampingPrefixObservation.AtContact t r p n xs marks) : ∃ u, SourceView t r p n xs u := by
  obtain ⟨key,id_,_,past,st,whole,stage,rows,_⟩ := found
  obtain ⟨u,view⟩ := (LampingContactAgreement.endpoint_exists ct).mp
    ⟨key,[],past.derivation.paths,st,id_,⟨_,past,whole,rfl⟩,by rwa [LampingRebasedHistory.empty_split],rows⟩
  exact ⟨u,.inl view⟩

open LampingRepeatedWindowAudit (early_unique)

/-- On the repeated-call input every enabled encounter has a marked source
    witness. Every selecting producer or fork reconstruction gives the same
    bit, over all splits of legal histories and either side of the square. -/
theorem repeated (pre : Steps (RefStep compareRequests) k RepeatedTrace.initial r) (live : HistoryOracle.LiveFan r p n) :
    Justifies reader source r p n d ↔ d = compareRequests r p n := by
  rw [justifies_iff closed]
  constructor
  · rintro ⟨xs,u,view,sel⟩
    obtain ⟨i,named,cl⟩ := RepeatedAllScheduleContacts.live_class pre live
    rw [RepeatedAllScheduleContacts.decision pre live cl]
    have base : r.initialNet = graph := RefState.initialNet_of_steps pre
    by_cases small : i.val < 4
    · have index : (i ≠ 0) ↔ (i.val ≠ 0) := not_congr (Fin.ext_iff ..)
      simpa only [index] using early_unique ⟨i.val,small⟩ base named view sel
    · have atCall (c : Bool) (id_ : ProducerBindingTransport.key r p n = some (LampingContactPrefixes.Repeated.key c)) : d = true := by
        have off : LampingReferencePaths.forkable r.initialNet (LampingContactPrefixes.Repeated.key c) = false := by
          rw [base]; cases c <;> decide +kernel
        have producerView := LampingReferencePaths.producer_view id_ off view
        exact Option.some.inj (sel.symm.trans (LampingRebasedExamples.Repeated.ann pre id_
          ((LampingContactAgreement.endpoint_exists closed).mpr ⟨u,producerView⟩)))
      have lt := i.isLt
      have last : i = 4 ∨ i = 5 := (show i.val = 4 ∨ i.val = 5 by omega).imp Fin.ext Fin.ext
      rcases last with rfl | rfl
      · exact atCall true named
      · exact atCall false named
  · rintro rfl
    obtain ⟨xs,marks,seen,sel⟩ := (LampingRepeatedReference.coverage pre live).1
    obtain ⟨u,view⟩ := promote closed seen
    exact ⟨xs,u,view,sel⟩

theorem open_first (pre : Steps (RefStep o) k Trace.openStart r) (early : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Justifies reader Source.openSource r p n d ↔ d = false := by
  have ct := OpenPlacementResult.closed
  rw [justifies_iff ct]
  have named := OpenLampingPinHistories.named_at_first pre early live
  have base : r.initialNet = Trace.openStart.initialNet := RefState.initialNet_of_steps pre
  constructor
  · rintro ⟨xs,u,view,sel⟩
    have pr := LampingReferencePaths.producer_view named (by rw [base]; decide +kernel) view
    rw [(LampingRebasedExamples.Open.first pre early live).mp ((LampingContactAgreement.endpoint_exists ct).mpr ⟨u,pr⟩)] at sel
    exact Option.some.inj (sel.symm.trans (by decide +kernel : BindingChoice.select LampingContactPrefixes.Open.coords = some false))
  · rintro rfl
    obtain ⟨u,view⟩ := (LampingNamedBindingExamples.open_contact pre early live).1
    exact ⟨_,u,view,by decide +kernel⟩

private theorem agrees : SourceAllowedRuns.AgreesFrom RepeatedTrace.initial (Fires reader source) (RefFire compareRequests) := by
  intro k r pre f s
  constructor
  · rintro ⟨⟨_,edge⟩,admitted⟩
    exact LampingReadingSpec.switch_at edge (fun d bit =>
      ((repeated pre (SourcePrefixReplay.fan_active edge bit)).mp (admitted d bit)).symm)
  · intro edge
    exact SourceTableSemantics.of_justified edge fun d bit =>
      (repeated pre (SourcePrefixReplay.fan_active edge bit)).mpr (SourceTableReference.recorded edge bit).symm

/-- Coverage on the source reader's own prefixes. The result includes
    every still-enabled fan, whether or not the scheduler fires it next. -/
theorem repeated_covered : SourceTableReference.Covered reader RepeatedTrace.placement source := by
  intro fs r p n path live
  have native := (SourceAllowedRuns.AgreesFrom.traces agrees .nil).mp path
  exact ⟨_,(repeated native.steps live).mpr rfl⟩

theorem repeated_answer (pre : Steps (Unlabelled (Fires reader source)) k RepeatedTrace.initial r)
    (live : HistoryOracle.LiveFan r p n) :
    SourceTableReference.answer reader r p n = some (compareRequests r p n) := by
  have native := agrees.prefixes.mp pre
  apply (SourceTableReference.answer_iff (RefState.source_of_steps closed native)).mpr
  refine ⟨(repeated native live).mpr rfl,fun wrong => ?_⟩
  have impossible := (repeated native live).mp wrong
  cases h : compareRequests r p n <;> simp [h] at impossible

/-- Includes the full frame sequence and the exact maximal outcomes. -/
theorem repeated_schedules :
    (Trace (Fires reader source) fs RepeatedTrace.initial r ↔ Trace (RefFire compareRequests) fs RepeatedTrace.initial r) ∧
    (MaximalRun (Unlabelled (Fires reader source)) RepeatedTrace.initial out ↔
      MaximalRun (RefStep compareRequests) RepeatedTrace.initial out) := ⟨agrees.traces .nil,agrees.maximal⟩

/-- At each live contact of the open-binding example, every placement
    admits either a two-event window or one actual cut seen by all four
    auxiliaries. In the latter case no such two-event window exists. -/
theorem open_placements (pre : Steps (RefStep compareRequests) k (refInit A Source.openSource) r)
    (live : HistoryOracle.LiveFan r p n) :
    LampingSourceTableReader.GraphChoice Source.openSource r p n (compareRequests r p n) ∨
      (¬ ∃ xs u, SourceView Source.openSource r p n xs u) ∧
        LampingCommonCut.Choice Source.openSource r p n (compareRequests r p n) ∧
        SourceTableReference.answer LampingSourceTableReader.withCommonCut r p n = some (compareRequests r p n) := by
  rcases LampingOpenContactAudit.source_or_cut pre live with cert | ⟨pair,named,missing,selected⟩
  · obtain ⟨xs,_,found,sel⟩ := cert.1
    obtain ⟨u,view⟩ := promote OpenPlacementResult.closed found
    exact .inl ((LampingSourceTableReader.graphChoice_iff OpenPlacementResult.closed).mpr
      ((justifies_iff OpenPlacementResult.closed).mpr ⟨xs,u,view,sel⟩))
  · refine .inr ⟨?_,LampingCommonCut.choice_of_query OpenPlacementResult.closed pre named selected,
      (LampingSourceTableReader.answer_missing OpenPlacementResult.closed pre named missing).trans selected⟩
    rintro ⟨_,_,view⟩
    have need := LampingSourceTableReader.requests_needed named view
    simp [missing] at need

/-- Every native reference prefix on this example has an actual marked
    source witness at every enabled pair, for arbitrary APP/LAPP placement. -/
theorem open_evidence (pre : Steps (RefStep compareRequests) k (refInit A Source.openSource) r)
    (live : HistoryOracle.LiveFan r p n) :
    Justifies LampingSourceTableReader.withCommonCut Source.openSource r p n (compareRequests r p n) := by
  rcases open_placements pre live with graph | ⟨_,_,answer⟩
  · obtain ⟨ps,rows,read,sel⟩ := (LampingSourceTableReader.graphChoice_iff OpenPlacementResult.closed).mp graph
    exact ⟨ps,rows,.inl read,sel⟩
  · exact ((SourceTableReference.answer_iff (RefState.source_of_steps OpenPlacementResult.closed pre)).mp answer).1

/-- Each of the eight exceptional placements really reaches the second
    case. Allowing arbitrary finite rebased windows cannot fill this gap. -/
theorem open_gap (outside : LampingOpenContactAudit.coveredPlacement A = false) :
    ∃ k r p n, Steps (RefStep compareRequests) k (refInit A Source.openSource) r ∧
      HistoryOracle.LiveFan r p n ∧ (¬ ∃ xs u, SourceView Source.openSource r p n xs u) ∧
      LampingCommonCut.Choice Source.openSource r p n (compareRequests r p n) ∧
      SourceTableReference.answer LampingSourceTableReader.withCommonCut r p n = some (compareRequests r p n) := by
  obtain ⟨k,r,p,n,_,pre,live,named,missing⟩ := LampingOpenContactAudit.missing_request outside
  rcases open_placements pre live with ⟨_,_,view,_⟩ | both
  · have need := LampingSourceTableReader.requests_needed named view
    simp [missing] at need
  · exact ⟨k,r,p,n,pre,live,both⟩

end S8S10.PortOrigin.LampingSourceTableCoverage
