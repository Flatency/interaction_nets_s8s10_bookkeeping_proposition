import S8S10.InputGraphMeetingExamples
import S8S10.InputGraphReferenceSubstitution
import S8S10.LampingChurchSchedules

namespace S8S10.PortOrigin.InputGraphChurchSchedules

open InputGraphMeetingExamples.EagerChurch (event count g k name domains same_input)
open InputGraphReferenceSubstitution (useAt recognized)
open TwoCommReadbackExample (source eager closed numeral)
open LampingChurchSchedules (seed permitted)
open LampingBinderCut (admissible)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)
open ProducerBindingTransport (key)
open SourceAllowedRuns (Allowed AgreesFrom)
open Schedule (Steps Trace Unlabelled MaximalRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev checked := Allowed (useAt source (admissible closed))

private theorem member_of_list {c : SourceHistoryJoin.Contact} (h : c ∈ LampingChurchForks.contacts) :
    ∃ i : Fin 6, event i = c := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨j,by simpa only [← count] using hj⟩,eq⟩

/-- Classification comes from the existing Lamping proof on arbitrary
    prefixes. Neither a contact index nor agreement of the two decisions
    is supplied by the scheduler. -/
theorem exchange : AgreesFrom seed checked permitted := by
  apply InputGraphReferenceSubstitution.substitute
  intro m r p n pre live accepted b
  obtain ⟨c,hc,same,admits,_⟩ := LampingChurchSchedules.enabled pre live
  obtain ⟨i,rfl⟩ := member_of_list hc
  obtain ⟨id,was,now⟩ := same
  obtain rfl : id = k i := Option.some.inj (was.symm.trans (InputGraphMeetingExamples.EagerChurch.named i))
  obtain ⟨fs,path,_⟩ := pre.labels
  have base : r.initialNet = g := RefState.initialNet_of_steps (LampingChurchSchedules.traces.mp path).steps
  have shape := domains i
  have noGroup := Option.isNone_iff_eq_none.mp shape.1
  simp only [recognized,now,Option.any_some,base,noGroup,Option.isSome_none,Bool.false_or,shape.2,beq_iff_eq] at accepted
  obtain rfl : i = (1 : Fin 6) := Fin.ext accepted
  have transfer (xs w) : reader InputGraphMeetingSpec.computed source r p n xs w ↔
      reader InputGraphMeetingSpec.computed source (event 1).state (event 1).positive (event 1).negative xs w := by
    simp only [reader,now,was,base,same_input]
  have decision : Justifies (reader InputGraphMeetingSpec.computed) source r p n b ↔ b = false := by
    unfold Justifies
    simp only [transfer]
    simpa only [Fin.val_one,true_and] using InputGraphMeetingExamples.EagerChurch.choice (b := b) 1
  have recorded : (event 1).answer = false := by decide +kernel
  rw [admits b,recorded]
  exact decision

/-- Keep the same ordered native frames, including administrative steps,
    even on a prefix that stops before reaching any fan. -/
theorem traces : Trace checked fs seed r ↔ Trace permitted fs seed r := exchange.traces .nil

theorem maximal : MaximalRun (Unlabelled checked) seed out ↔ MaximalRun (Unlabelled permitted) seed out :=
  exchange.maximal

theorem result (run : MaximalRun (Unlabelled checked) seed out) :
    ∃ r, out = some (36,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 :=
  LampingChurchSchedules.every_maximal (maximal.mp run)

end S8S10.PortOrigin.InputGraphChurchSchedules
