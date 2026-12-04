import S8S10.ProducerShellHistories

namespace S8S10.PortOrigin.ProducerPortReference

open Source (Addr openSource)
open Schedule (Steps)
open CompleteKeyReference (reader)
open CompleteMeetingKeys (key)
open ProducerShellRows (reports)
open BinaryCopyExamples (openTickets repTickets Exposed)
open ProducerShellHistories (open_rows repeat_rows)
open CompleteKeyTraceExample.OpenBinding (firstName)
open SocketRowHistory (At)
open LambdaSocketRows (cells paths)

private theorem native_reports (ct : t.Closed) (path : Steps (RefStep o) len (refInit A t) r)
    (site : key t r p n = some nm)
    (old : CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph (compileRoot A t)) t (compileRoot A t) nm = some prior)
    (decoded : SocketRowHistory.fromKey (compileRoot A t) prior = some tickets)
    (valid : FiniteSourceHistory.check (ProducerShellRows.rowCheck t tickets) fuel (FiniteSourceHistory.initial t) = true) :
    reader reports t r p n xs w ↔ SocketRowHistory.reports At t (compileRoot A t) prior xs w := by
  simpa only [reader,site,Option.some.injEq,exists_eq_left',RefState.initialNet_of_steps path] using
    (ProducerShellRows.at_key (xs := xs) (w := w) ct old decoded valid)

private theorem open_key :
    CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph Trace.openStart.net) openSource Trace.openStart.net firstName =
      some BinaryCopyExamples.openKey := by decide +kernel

set_option maxRecDepth 100000 in
theorem open_reports (path : Steps (RefStep o) len Trace.openStart r)
    (site : key openSource r p n = some firstName) :
    reader reports openSource r p n xs w ↔
      SocketRowHistory.reports At openSource Trace.openStart.net BinaryCopyExamples.openKey xs w :=
  native_reports OpenPlacementResult.closed path site open_key BinaryCopyExamples.open_native open_rows

theorem repeated_reports (path : Steps (RefStep o) len RepeatedTrace.initial r)
    (site : CompleteRepeatedCalls.Named r p n c) :
    reader reports RepeatedSource.source r p n xs w ↔
      SocketRowHistory.reports At RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) xs w :=
  native_reports RepeatedCoverageFrontier.closed path site (CompleteRepeatedCalls.sockets c)
    (BinaryCopyExamples.repeated_native c) (repeat_rows c)

/-- Any source history that exposes both rows has evidence, even when
    the rows are never ready together. All reports have the same binding
    geometry; their marked witnesses are those of their own source cuts. -/
theorem open_histories (path : Steps (RefStep o) len Trace.openStart r)
    (site : key openSource r p n = some firstName) :
    ((∃ w, reader reports openSource r p n xs w) ↔ Exposed openSource openTickets xs) ∧
    ∀ w, reader reports openSource r p n xs w →
      BindingChoice.select w = some false ∧ ∃ a : Bool → LambdaSocketRows.Answer,
        w = cells a ∧ ∀ i, At openSource openTickets xs i (a i) ∧ paths (a i) = BinaryCopyExamples.openExpect i := by
  have eq := fun w => open_reports (xs := xs) (w := w) path site
  refine ⟨(exists_congr eq).trans (BinaryCopyExamples.exists_iff BinaryCopyExamples.open_cert BinaryCopyExamples.open_native),?_⟩
  intro w hit
  have src := (eq w).mp hit
  refine ⟨BinaryCopyExamples.open_select src,?_⟩
  obtain ⟨_,a,_,id,_,rows,rfl⟩ := src
  cases Option.some.inj (id.symm.trans BinaryCopyExamples.open_native)
  exact ⟨a,rfl,fun i => ⟨rows i,BinaryCopyExamples.geometry BinaryCopyExamples.open_cert (rows i)⟩⟩

theorem repeated_histories (path : Steps (RefStep o) len RepeatedTrace.initial r)
    (site : CompleteRepeatedCalls.Named r p n c) :
    ((∃ w, reader reports RepeatedSource.source r p n xs w) ↔ Exposed RepeatedSource.source (repTickets c) xs) ∧
    ∀ w, reader reports RepeatedSource.source r p n xs w →
      BindingChoice.select w = some true ∧ ∃ a : Bool → LambdaSocketRows.Answer,
        w = cells a ∧ ∀ i, At RepeatedSource.source (repTickets c) xs i (a i) ∧ paths (a i) = BinaryCopyExamples.repExpect i := by
  have eq := fun w => repeated_reports (xs := xs) (w := w) path site
  refine ⟨(exists_congr eq).trans (BinaryCopyExamples.exists_iff (BinaryCopyExamples.repeated_cert c)
    (BinaryCopyExamples.repeated_native c)),?_⟩
  intro w hit
  have src := (eq w).mp hit
  refine ⟨BinaryCopyExamples.repeated_select c src,?_⟩
  obtain ⟨_,a,_,id,_,rows,rfl⟩ := src
  cases Option.some.inj (id.symm.trans (BinaryCopyExamples.repeated_native c))
  exact ⟨a,rfl,fun i => ⟨rows i,BinaryCopyExamples.geometry (BinaryCopyExamples.repeated_cert c) (rows i)⟩⟩

/-- The two rows come from a single concrete script on which they cannot
    both be ready at any one cut. -/
theorem staggered (path : Steps (RefStep o) len Trace.openStart r)
    (site : key openSource r p n = some firstName) :
    (∃ w, reader reports openSource r p n OpenLocalHistory.staggered w ∧ BindingChoice.select w = some false) ∧
    ∀ n : Fin (OpenLocalHistory.staggered.length + 1),
      ((FiniteSourceHistory.run (FiniteSourceHistory.initial openSource) (OpenLocalHistory.staggered.take n.val)).map fun s =>
        (LambdaSocketRows.locate openSource s openTickets false).isSome &&
        (LambdaSocketRows.locate openSource s openTickets true).isSome) = some false := by
  obtain ⟨⟨w,hit⟩,separate⟩ := SocketRowExposures.staggered
  exact ⟨⟨w,(open_reports path site).mpr hit,BinaryCopyExamples.open_select hit⟩,separate⟩

end S8S10.PortOrigin.ProducerPortReference
