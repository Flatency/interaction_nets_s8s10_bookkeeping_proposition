import S8S10.ResidualCutReference
import S8S10.CopiedReturnCalls

namespace S8S10.PortOrigin.ResidualCutCalls

open ResidualCutReference (base reports)
open ProducerBindingTransport (key Key)
open BinaryCopyExamples (openKey repKey)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Justifies)

/-- In a common beta cut every positive and negative use has the same
    lexical binder in the input. One unequal pair rules out the window. -/
def apart (t : Term) (w : LampingBinderCut.Window) (i j : Bool) :=
  (w.pins.pos.get i).uses.any fun v =>
    (w.pins.neg.get j).uses.any fun u => Source.binderAt t v != Source.binderAt t u

/-- A missing window, or two uses of different binders on these arms,
    precludes every residual report, even one whose cells are empty. -/
def silentAt (t : Term) (g : Net Tag) (k : Key) (i j : Bool) :=
  (LampingBinderCut.window g k).all fun w => apart t w i j

theorem silent (ct : t.Closed) (off : silentAt t g k i j = true) :
    ¬ ResidualCutReports.reports t g k xs table := by
  rintro ⟨pre,s,e,_,ran,hit,_,_⟩
  obtain ⟨⟨w,win,moved⟩,cut,_,_⟩ := ResidualInitialCut.read_spec hit
  have different : apart t w i j = true := by simpa [silentAt,win] using off
  obtain ⟨v,hv,other⟩ := List.any_eq_true.mp different
  obtain ⟨u,hu,neq⟩ := List.any_eq_true.mp other
  obtain ⟨_,_,left,right⟩ := ResidualGroupedAgreement.same_owner ct ran moved cut hv hu
  simp [left,right] at neq

theorem old_rows (ct : t.Closed) (off : silentAt t g k i j = true) :
    reports t g k xs w ↔ base t g k xs w :=
  ⟨fun h => h.elim id (fun extra => (silent ct off extra).elim),Or.inl⟩

private theorem open_closed : Source.openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

private theorem open_apart :
    (LampingBinderCut.window Trace.openStart.net openKey).any (fun w => apart Source.openSource w false false) = true := by
  decide +kernel

theorem open_silent : ¬ ResidualCutReports.reports Source.openSource Trace.openStart.net openKey xs w := by
  obtain ⟨_,win,bad⟩ := (Option.any_eq_true ..).mp open_apart
  exact silent open_closed (i := false) (j := false) (by simpa [silentAt,win] using bad)

theorem repeated_window (b : Bool) : LampingBinderCut.window RepeatedTrace.initial.net (repKey b) = none := by
  apply Option.isNone_iff_eq_none.mp
  cases b <;> decide +kernel

theorem repeated_silent (b : Bool) :
    ¬ ResidualCutReports.reports RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w := by
  exact silent RepeatedCoverageFrontier.closed (i := false) (j := false) (by simp [silentAt,repeated_window])

/-- Both sides have exactly the same ordered cells on the same script. -/
theorem open_rows : reports Source.openSource Trace.openStart.net openKey xs w ↔
    BinderReferenceCalls.rows Source.openSource Trace.openStart.net openKey xs w := by
  exact (or_iff_left_of_imp (fun h => (open_silent h).elim)).trans CopiedReturnCalls.open_rows

theorem repeated_rows (b : Bool) : reports RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w ↔
    BinderReferenceCalls.rows RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w := by
  exact (or_iff_left_of_imp (fun h => (repeated_silent b h).elim)).trans (CopiedReturnCalls.repeated_rows b)

private theorem transport {t : Term} {r : RefState} (id : key r p n = some k) (base_ : r.initialNet = g)
    (one : ∀ {xs w}, reports t g k xs w ↔ BinderReferenceCalls.rows t g k xs w) :
    Justifies (reader reports) t r p n d ↔ Justifies (reader BinderReferenceCalls.rows) t r p n d := by
  rw [SharedInputGraphSpec.named _ id,SharedInputGraphSpec.named _ id,base_]
  simp only [Selects,one]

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

end S8S10.PortOrigin.ResidualCutCalls
