import S8S10.PositiveReportSupport
import S8S10.LocalCutHistory
import S8S10.ResidualCutCalls

namespace S8S10.PortOrigin.ConfirmedCallReports

open BinaryCopyExamples (openKey repKey)
open SourceReportSchedules (Reports reader Selects)
open SourceTableSemantics (Justifies)
open ProducerBindingTransport (key)
open BindingChoice (binding select)

abbrev reports := PositiveReportSupport.confirmed LocalCutHistory.combined

/-- The geometric reason for silence applies to every locally accepted
    history, even if it duplicates occurrences elsewhere in the source. -/
theorem local_silent (ct : t.Closed) (off : ResidualCutCalls.silentAt t g k i j = true) :
    ¬ LocalCutHistory.reports t g k xs table := by
  rintro ⟨_,pre,s,e,_,_,ran,hit,_,_⟩
  obtain ⟨⟨w,win,moved⟩,cut,_,_⟩ := ResidualInitialCut.read_spec hit
  have different : ResidualCutCalls.apart t w i j = true := by simpa [ResidualCutCalls.silentAt,win] using off
  obtain ⟨v,hv,other⟩ := List.any_eq_true.mp different
  obtain ⟨u,hu,neq⟩ := List.any_eq_true.mp other
  obtain ⟨_,_,left,right⟩ := ResidualGroupedAgreement.same_owner ct ran moved cut hv hu
  simp [left,right] at neq

private theorem open_combined : LocalCutHistory.combined Source.openSource Trace.openStart.net openKey xs w ↔
    BinderReferenceCalls.rows Source.openSource Trace.openStart.net openKey xs w := by
  have ct := (no_unresolved_iff_closed Source.openPlace Source.openSource).mp (by decide +kernel)
  have off : ResidualCutCalls.silentAt Source.openSource Trace.openStart.net openKey false false = true := by decide +kernel
  exact (or_iff_left_of_imp (fun h => (local_silent ct off h).elim)).trans CopiedReturnCalls.open_rows

private theorem repeated_combined (b : Bool) :
    LocalCutHistory.combined RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w ↔
    BinderReferenceCalls.rows RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w := by
  have off : ResidualCutCalls.silentAt RepeatedSource.source RepeatedTrace.initial.net (repKey b) false false = true := by
    simp [ResidualCutCalls.silentAt,ResidualCutCalls.repeated_window]
  exact (or_iff_left_of_imp (fun h => (local_silent RepeatedCoverageFrontier.closed off h).elim)).trans
    (CopiedReturnCalls.repeated_rows b)

theorem open_support (hit : LocalCutHistory.combined Source.openSource Trace.openStart.net openKey xs w) (i j : Bool) :
    binding w i j := by
  have pick := BinaryCopyExamples.open_select (open_combined.mp hit)
  exact ((((BindingChoice.select_eq_some_iff ..).mp pick).2 false).mpr rfl i j).mp (Patch.supports_comm i j)

theorem repeated_support (b : Bool)
    (hit : LocalCutHistory.combined RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w) (i j : Bool) :
    binding w i j ↔ i = j := by
  have pick := BinaryCopyExamples.repeated_select b ((repeated_combined b).mp hit)
  simpa only [Patch.supports_ann,beq_iff_eq] using
    ((((BindingChoice.select_eq_some_iff ..).mp pick).2 true).mpr rfl i j).symm

/-- Every original ordered table survives confirmation on its own source
    script. The universal comparison includes reports that were never
    supplied as witnesses of a decision. -/
theorem open_rows : reports Source.openSource Trace.openStart.net openKey xs w ↔
    BinderReferenceCalls.rows Source.openSource Trace.openStart.net openKey xs w := by
  refine ⟨fun h => open_combined.mp h.1,fun h => ?_⟩
  exact ⟨open_combined.mpr h,fun _ _ _ i j _ => open_support (open_combined.mpr h) i j⟩

theorem repeated_rows (b : Bool) : reports RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w ↔
    BinderReferenceCalls.rows RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w := by
  refine ⟨fun h => (repeated_combined b).mp h.1,fun h => ?_⟩
  have seen := (repeated_combined b).mpr h
  exact ⟨seen,fun _ _ other i j hit => (repeated_support b seen i j).mpr ((repeated_support b other i j).mp hit)⟩

private theorem transport {t : Term} {r : RefState} (named : key r p n = some k) (input : r.initialNet = g)
    (all_ : ∀ {xs w}, reports t g k xs w ↔ BinderReferenceCalls.rows t g k xs w) :
    Justifies (reader reports) t r p n d ↔ Justifies (reader BinderReferenceCalls.rows) t r p n d := by
  rw [SharedInputGraphSpec.named _ named,SharedInputGraphSpec.named _ named,input]
  simp only [Selects,all_]

theorem open_first (pre : Schedule.Steps (RefStep o) nSteps Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Justifies (reader reports) Source.openSource r p n d ↔ d = false := by
  obtain ⟨_,base_,_,⟨_,id,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have name : key r p n = some openKey := id.trans (canonical.symm.trans (Option.some_get _).symm)
  exact (transport name base_ open_rows).trans (SocketRowExposures.open_first pre first live)

theorem repeated_site (b : Bool) (pre : Schedule.Steps (RefStep o) nSteps RepeatedTrace.initial r)
    (named : RepeatedAllScheduleContacts.classify r p n = some (if b then 4 else 5)) :
    Justifies (reader reports) RepeatedSource.source r p n d ↔ d = true := by
  have name : key r p n = some (repKey b) := (RepeatedAllScheduleContacts.classify_iff (i := if b then 4 else 5)).mp named
  exact (transport name (RefState.initialNet_of_steps pre) (repeated_rows b)).trans (SocketRowExposures.repeated_site b pre named)

theorem staggered : ∃ w, reports Source.openSource Trace.openStart.net openKey OpenLocalHistory.staggered w :=
  SocketRowExposures.staggered.1.imp fun _ h => open_rows.mpr h

theorem two_orders (early b : Bool) : ∃ w,
    reports RepeatedSource.source RepeatedTrace.initial.net (repKey b) (SocketRowExposures.order early) w :=
  (SocketRowExposures.repeated_reports early b).imp fun _ h => (repeated_rows b).mpr h

end S8S10.PortOrigin.ConfirmedCallReports
