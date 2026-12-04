import S8S10.SharedInputGraphSpec
import S8S10.InputGraphChurchSchedules

namespace S8S10.PortOrigin.SharedInputChurch

open TwoCommReadbackExample (source eager closed numeral)
open InputGraphMeetingExamples.EagerChurch (event k g same_input)
open SharedInputGraphSpec (computed)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Justifies Fires)
open ProducerBindingTransport (key)
open Schedule (Steps Trace Unlabelled MaximalRun)
open LampingChurchSchedules (seed permitted)
open LampingSourceTableReader (markings)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Expected tables are calculated solely from native geometry and the one
    source beta located by the pins. This function is used to compare reports,
    never as the definition of the reader or as an admission rule. -/
def cells (i : Fin 6) : FanJointWitness.Cells :=
  match InputGraphSocketBindings.exposure source g (k i) with
  | some e => markings e.next (e.ports.rows source e.next)
  | none => CommResidualPorts.candidates g (k i).1 (k i).2

private def socket (i : Fin 6) := InputGraphSocketBindings.exposure source g (k i)
private def spine (i : Fin 6) := CommForkRecognition.site (k i)

theorem domains : ∀ i : Fin 6,
    (spine i).any (CommForkRecognition.check g source) = decide (i.val < 2) ∧
    ((spine i).isSome → (spine i).any (fun a => a.cut == [])) ∧
    (socket i).isSome = decide (2 ≤ i.val) ∧ ((socket i).isSome → (socket i).any (fun e => e.cut == [])) := by
  decide +kernel

theorem recorded : ∀ i : Fin 6, BindingChoice.select (cells i) = some (event i).answer ∧
    (event i).answer = decide (2 ≤ i.val) := by decide +kernel

theorem reports (i : Fin 6) (obs : computed source g (k i) xs w) : w = cells i := by
  obtain ⟨sp,_,soc,_⟩ := domains i
  rcases obs with fromOld | fromSpine | fromSocket
  · have report : reader InputGraphMeetingSpec.computed source (event i).state (event i).positive (event i).negative xs w :=
      ⟨k i,InputGraphMeetingExamples.EagerChurch.named i,(same_input i).symm ▸ fromOld⟩
    obtain ⟨one,_,eq⟩ := (InputGraphMeetingExamples.EagerChurch.reports i).mp report
    obtain rfl : i = 1 := Fin.ext one
    exact eq.trans (by rfl)
  · have hit := ((InputGraphSpineBindings.reports_iff closed).mp fromSpine).1
    change (spine i).any (CommForkRecognition.check g source) = true at hit
    have early : i.val < 2 := of_decide_eq_true (sp.symm.trans hit)
    have none_ : socket i = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (soc.trans (decide_eq_false (by omega))))
    change InputGraphSocketBindings.exposure source g (k i) = none at none_
    simpa [cells,none_] using InputGraphSpineBindings.determined closed fromSpine
  · obtain ⟨e,hit,_,rfl⟩ := (InputGraphSocketBindings.reports_iff closed).mp fromSocket
    simp [cells,hit]

/-- Every one of the six producer pairs has a report on the very same
    one-step root script. No table definition mentions this sample index. -/
theorem witness (i : Fin 6) : computed source g (k i) [[]] (cells i) := by
  obtain ⟨sp,sc,soc,cut⟩ := domains i
  by_cases early : i.val < 2
  · obtain ⟨a,found,valid⟩ := (Option.any_eq_true ..).mp (sp.trans (decide_eq_true early))
    have atRoot := sc (Option.isSome_iff_exists.mpr ⟨_,found⟩)
    simp only [found,Option.any_some,beq_iff_eq] at atRoot
    obtain ⟨one,_⟩ := InputGraphSpineBindings.start_report closed found (CommForkRecognition.check_iff.mp valid)
    have val : computed source g (k i) [a.cut] _ := Or.inr (Or.inl one)
    exact reports i val ▸ atRoot ▸ val
  · obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp (soc.trans (decide_eq_true (by omega)))
    have atRoot := cut (Option.isSome_iff_exists.mpr ⟨_,found⟩)
    simp only [found,Option.any_some,beq_iff_eq] at atRoot
    have one : computed source g (k i) [e.cut] (markings e.next (e.ports.rows source e.next)) :=
      Or.inr (Or.inr ((InputGraphSocketBindings.reports_iff closed).mpr ⟨e,found,rfl,rfl⟩))
    exact reports i one ▸ atRoot ▸ one

theorem choice (i : Fin 6) : Selects computed source g (k i) d ↔ d = (event i).answer := by
  constructor
  · rintro ⟨_,w,rd,sel⟩
    rw [reports i rd] at sel
    exact Option.some.inj (sel.symm.trans (recorded i).1)
  · rintro rfl
    exact ⟨_,_,witness i,(recorded i).1⟩

private theorem sample_mem {c : SourceHistoryJoin.Contact} (h : c ∈ LampingChurchForks.contacts) :
    ∃ i : Fin 6, event i = c := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨j,by simpa only [← InputGraphMeetingExamples.EagerChurch.count] using hj⟩,eq⟩

private theorem live (pre : Steps (Unlabelled permitted) m seed r) (active : HistoryOracle.LiveFan r p n) :
    ∃ i : Fin 6, key r p n = some (k i) ∧ r.initialNet = g ∧
      ∀ b, LampingBinderCut.admissible closed r p n b ↔ b = (event i).answer := by
  obtain ⟨c,mem,same,admits,_⟩ := LampingChurchSchedules.enabled pre active
  obtain ⟨i,rfl⟩ := sample_mem mem
  obtain ⟨id,was,now⟩ := same
  obtain rfl : id = k i := Option.some.inj (was.symm.trans (InputGraphMeetingExamples.EagerChurch.named i))
  obtain ⟨_,tr,_⟩ := pre.labels
  exact ⟨i,now,RefState.initialNet_of_steps (LampingChurchSchedules.traces.mp tr).steps,admits⟩

abbrev checked := Fires (reader computed) source

theorem exchange : SourceAllowedRuns.AgreesFrom seed checked permitted := by
  intro m r pre f u
  have correspond (p n : Nat) (ready : HistoryOracle.LiveFan r p n) (b) :
      Justifies (reader computed) source r p n b ↔ LampingBinderCut.admissible closed r p n b := by
    obtain ⟨i,id,base,admits⟩ := live pre ready
    rw [SharedInputGraphSpec.named _ id,base,choice,admits]
  constructor
  · rintro ⟨⟨d,step⟩,why⟩
    exact ⟨⟨fun _ _ _ => d,step⟩,fun b bit => (correspond _ _ (SourcePrefixReplay.fan_active step bit) b).mp (why b bit)⟩
  · rintro ⟨⟨o,step⟩,why⟩
    exact SourceTableSemantics.of_justified step (fun b bit => (correspond _ _ (SourcePrefixReplay.fan_active step bit) b).mpr (why b bit))

/-- The meeting is located from the arbitrary waiting pair, before any
    choice at that site. Every other legal source report agrees on all four
    lists, even when supplied by a different decoder. -/
theorem at_waiting (pre : Steps (Unlabelled checked) m seed r) (active : HistoryOracle.LiveFan r p n) :
    ∃ i : Fin 6, key r p n = some (k i) ∧ reader computed source r p n [[]] (cells i) ∧
      (∀ xs w, reader computed source r p n xs w → w = cells i) ∧
      ∀ b, Justifies (reader computed) source r p n b ↔ b = decide (2 ≤ i.val) := by
  obtain ⟨i,id,base,_⟩ := live (exchange.prefixes.mp pre) active
  refine ⟨i,id,⟨_,id,base.symm ▸ witness i⟩,?_,?_⟩
  · rintro xs w ⟨name,hit,rd⟩
    cases Option.some.inj (hit.symm.trans id)
    exact reports i (base ▸ rd)
  · intro b; rw [SharedInputGraphSpec.named _ id,base,choice,(recorded i).2]

theorem result (run : MaximalRun (Unlabelled checked) seed out) :
    ∃ r, out = some (36,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 :=
  LampingChurchSchedules.every_maximal (exchange.maximal.mp run)

end S8S10.PortOrigin.SharedInputChurch
