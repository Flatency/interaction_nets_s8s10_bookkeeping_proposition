import S8S10.SharedInputChurch
import S8S10.InputGraphCopyWindows

namespace S8S10.PortOrigin.WindowedChurchSchedules

open TwoCommReadbackExample (source eager closed numeral)
open InputGraphMeetingExamples.EagerChurch (event k g)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies Fires)
open InputGraphCopyWindows (allReports)
open SharedInputChurch (cells)
open ProducerBindingTransport (key)
open Schedule (Steps Trace Unlabelled MaximalRun)
open LampingChurchSchedules (seed)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem pins_match : ∀ i : Fin 6, (FrozenSocketOrigins.pins source g (k i)).all fun p =>
    [false,true].all fun l => [false,true].all fun r => p.cells l r == cells i l r := by decide +kernel

theorem exact_table (i : Fin 6) (rep : allReports source g (k i) xs w) : w = cells i := by
  rcases rep with before | extra
  · exact SharedInputChurch.reports i before
  · obtain ⟨p,pins,_⟩ := (InputGraphCopyWindows.reports_iff closed).mp extra
    rw [InputGraphCopyWindows.value closed pins extra]
    have law := pins_match i
    simp only [pins,Option.all_some,List.all_eq_true,beq_iff_eq] at law
    funext l r
    exact law l (by cases l <;> simp) r (by cases r <;> simp)

abbrev checked := Fires (reader allReports) source

theorem exchange : SourceAllowedRuns.AgreesFrom seed checked SharedInputChurch.checked := by
  intro m r pre f u
  constructor
  · rintro ⟨raw,why⟩
    refine ⟨raw,fun b atFan => ?_⟩
    obtain ⟨_,one⟩ := raw
    obtain ⟨i,id,old,_,_⟩ := SharedInputChurch.at_waiting pre (SourcePrefixReplay.fan_active one atFan)
    obtain ⟨xs,w,⟨other,hit,rd⟩,sel⟩ := why b atFan
    cases Option.some.inj (hit.symm.trans id)
    obtain ⟨_,path,_⟩ := pre.labels
    have base : r.initialNet = g := RefState.initialNet_of_steps (LampingChurchSchedules.traces.mp
      ((SharedInputChurch.exchange.traces .nil).mp path)).steps
    rw [exact_table (w := w) i (base ▸ rd)] at sel
    exact ⟨_,_,old,sel⟩
  · rintro ⟨raw,why⟩
    refine ⟨raw,fun b atFan => ?_⟩
    obtain ⟨xs,w,⟨id,hit,rd⟩,sel⟩ := why b atFan
    exact ⟨xs,w,⟨id,hit,Or.inl rd⟩,sel⟩

/-- At every waiting pair all allowed source scripts give the same four
    lists and the root beta suffices, after adding dynamic copy windows. -/
theorem waiting (pre : Steps (Unlabelled checked) m seed r) (active : HistoryOracle.LiveFan r p n) :
    ∃ i : Fin 6, key r p n = some (k i) ∧ reader allReports source r p n [[]] (cells i) ∧
      (∀ xs w, reader allReports source r p n xs w → w = cells i) ∧
      ∀ b, Justifies (reader allReports) source r p n b ↔ b = decide (2 ≤ i.val) := by
  have prev := exchange.prefixes.mp pre
  obtain ⟨i,id,_,_,_⟩ := SharedInputChurch.at_waiting prev active
  obtain ⟨_,path,_⟩ := prev.labels
  have base : r.initialNet = g := RefState.initialNet_of_steps (LampingChurchSchedules.traces.mp
    ((SharedInputChurch.exchange.traces .nil).mp path)).steps
  have sample : reader allReports source r p n [[]] (cells i) :=
    ⟨_,id,base.symm ▸ Or.inl (SharedInputChurch.witness i)⟩
  have law {xs w} (rd : reader allReports source r p n xs w) : w = cells i := by
    obtain ⟨other,hit,obs⟩ := rd
    cases Option.some.inj (hit.symm.trans id)
    exact exact_table i (base ▸ obs)
  refine ⟨i,id,sample,fun _ _ h => law h,fun b => ?_⟩
  have expected := (SharedInputChurch.recorded i).1.trans (congrArg some (SharedInputChurch.recorded i).2)
  exact ⟨fun ⟨_,_,rd,sel⟩ => Option.some.inj (sel.symm.trans (law rd ▸ expected)),
    fun eq => ⟨_,_,sample,eq ▸ expected⟩⟩

theorem result (tr : MaximalRun (Unlabelled checked) seed out) :
    ∃ r, out = some (36,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 :=
  SharedInputChurch.result (exchange.maximal.mp tr)

end S8S10.PortOrigin.WindowedChurchSchedules
