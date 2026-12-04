import S8S10.CopiedReturnReference
import S8S10.BinderReferenceCalls

namespace S8S10.PortOrigin.CopiedReturnCalls

open CopiedReturnReference (base reports)
open BinaryCopyExamples (openKey repKey)
open ProducerBindingTransport (key Key)
open DynamicCopySockets (pin root cells)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Justifies)

/-- If either native producer has no pin at even one auxiliary port, no
    source script can produce a complete four-cell report for the new reader. -/
theorem silent {k : Key} (off : pin g k.1 i = none ∨ pin g k.2 j = none) :
    ¬ CopiedProducerReports.reports t g k ps w := by
  rintro ⟨pre,s,c,u,_,_,_,_,cover,_⟩
  obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp (Option.some_get (cover i j)).symm
  obtain ⟨b,right,_⟩ := Option.bind_eq_some_iff.mp rest
  rcases off with no | no
  · simp [root,no] at left
  · simp [root,no] at right

theorem old_rows {k : Key} (off : pin g k.1 i = none ∨ pin g k.2 j = none) :
    reports t g k xs w ↔ base t g k xs w :=
  ⟨fun h => h.elim id (fun extra => (silent off extra).elim),Or.inl⟩

private theorem old_at {r : RefState} (named : key r p n = some k)
    (off : pin r.initialNet k.1 i = none ∨ pin r.initialNet k.2 j = none) :
    Justifies (reader reports) t r p n d ↔ Justifies (reader base) t r p n d := by
  rw [SharedInputGraphSpec.named _ named,SharedInputGraphSpec.named _ named]
  simp only [Selects,old_rows off]

private theorem open_pin : pin Trace.openStart.net openKey.1 false = none := by decide +kernel
private theorem rep_pin (b : Bool) : pin RepeatedTrace.initial.net (repKey b).1 false = none := by
  cases b <;> decide +kernel

/-- Preservation of every ordered table, not just the accepted patch. -/
theorem open_rows : reports Source.openSource Trace.openStart.net openKey xs w ↔
    BinderReferenceCalls.rows Source.openSource Trace.openStart.net openKey xs w :=
  (old_rows (j := false) (.inl open_pin)).trans BinderReferenceCalls.open_rows

theorem repeated_rows (b : Bool) : reports RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w ↔
    BinderReferenceCalls.rows RepeatedSource.source RepeatedTrace.initial.net (repKey b) xs w :=
  (old_rows (j := false) (.inl (rep_pin b))).trans (BinderReferenceCalls.repeated_rows b)

theorem open_first (pre : Schedule.Steps (RefStep o) nSteps Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Justifies (reader reports) Source.openSource r p n d ↔ d = false := by
  obtain ⟨_,base_,_,⟨_,id,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have name : key r p n = some openKey := id.trans (canonical.symm.trans (Option.some_get _).symm)
  exact (old_at (j := false) name (.inl (base_ ▸ open_pin))).trans (BinderReferenceCalls.open_first pre first live)

theorem repeated_site (b : Bool) (pre : Schedule.Steps (RefStep o) nSteps RepeatedTrace.initial r)
    (named : RepeatedAllScheduleContacts.classify r p n = some (if b then 4 else 5)) :
    Justifies (reader reports) RepeatedSource.source r p n d ↔ d = true := by
  have id : key r p n = some (repKey b) := (RepeatedAllScheduleContacts.classify_iff (i := if b then 4 else 5)).mp named
  have base_ : r.initialNet = RepeatedTrace.initial.net := RefState.initialNet_of_steps pre
  exact (old_at (j := false) id (.inl (base_ ▸ rep_pin b))).trans (BinderReferenceCalls.repeated_site b pre named)

end S8S10.PortOrigin.CopiedReturnCalls
