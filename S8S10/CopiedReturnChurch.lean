import S8S10.CopiedReturnCalls
import S8S10.CopiedReturnDecisions
import S8S10.BinderAndSubtreeExamples

namespace S8S10.PortOrigin.CopiedReturnChurch

open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires Justifies)
open TwoCommReadbackExample (source closed numeral)
open CopiedReturnReference (base reports)
open DynamicCopySockets (pin)
open Schedule (Unlabelled MaximalRun)

abbrev fires := Fires (reader reports) source

/-- Only a former COMM needs a pin check. A missing pin rules out every
    copied-producer report at that contact, for every source history. -/
private def test (g : Net Tag) (k : ProducerBindingTransport.Key) (d : Bool) :=
  d || ((pin g k.1 false).isNone || (pin g k.2 false).isNone)

private theorem sound (ok : test g k d = true) (pick : Selects CopiedProducerReports.reports source g k b) : b = d := by
  rcases Bool.or_eq_true_iff.mp ok with ann | off
  · cases b with
    | false => exact (CopiedReturnDecisions.no_new_comm pick).elim
    | true => exact ann.symm
  · obtain ⟨_,_,h,_⟩ := pick
    rcases Bool.or_eq_true_iff.mp off with no | no
    · exact (CopiedReturnCalls.silent (j := false) (.inl (Option.isNone_iff_eq_none.mp no)) h).elim
    · exact (CopiedReturnCalls.silent (i := false) (.inr (Option.isNone_iff_eq_none.mp no)) h).elim

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

namespace Frozen
open FrozenBinderWitness (g fs id)

private theorem tests : ∀ i : Fin 18, test g (id i) (FrozenBinderWitness.event i).answer = true := by decide +kernel

theorem contacts : TerminalReportTables.Decisions reports allLAPP source fs FrozenBinderWitness.stop := by
  let old := BinderAndSubtreeExamples.Frozen.contacts
  refine ⟨old.raw,old.terminal,?_⟩
  intro c mem
  obtain ⟨k,name,law⟩ := old.choices c mem
  obtain ⟨j,within,eq⟩ := List.mem_iff_getElem.mp (show c ∈ FrozenBinderWitness.sites from mem)
  let i : Fin 18 := ⟨j,by simpa only [FrozenBinderWitness.count] using within⟩
  have same : FrozenBinderWitness.event i = c := eq
  subst c
  cases Option.some.inj ((FrozenBinderWitness.named i).symm.trans name)
  refine ⟨_,FrozenBinderWitness.named i,fun b => ?_⟩
  rw [SharedInputGraphSpec.selects_add,law]
  exact ⟨fun h => h.elim _root_.id (sound (tests i)),Or.inl⟩

/-- The extension preserves the complete labelled step relation on all
    reachable frozen prefixes, including permits at concurrently live fans. -/
theorem schedules : SourceAllowedRuns.AgreesFrom LampingFrozenAdmission.seed fires BinderAndSubtreeExamples.fires := by
  let old := BinderAndSubtreeExamples.Frozen.contacts
  intro n r pre f z
  have path := (SourceAllowedRuns.AgreesFrom.prefixes (old.agrees closed)).mp pre
  have input := RefState.initialNet_of_steps path
  apply and_congr_right
  rintro ⟨o,edge⟩
  apply forall_congr'; intro b
  apply forall_congr'; intro paid
  obtain ⟨c,mem,k,named,here⟩ := old.enabled closed path (SourcePrefixReplay.fan_active edge paid)
  obtain ⟨oldName,oldId,law⟩ := old.choices c mem
  obtain ⟨newName,newId,newLaw⟩ := contacts.choices c mem
  cases Option.some.inj (named.symm.trans oldId)
  cases Option.some.inj (named.symm.trans newId)
  rw [SharedInputGraphSpec.named reports here,SharedInputGraphSpec.named base here,input]
  exact (newLaw b).trans (law b).symm

theorem counted : Schedule.Trace fires fs LampingFrozenAdmission.seed FrozenBinderWitness.stop ∧
    fs.length = 89 ∧ (fs.filterMap (·.action.pairing)).count false = 6 ∧
    (fs.filterMap (·.action.pairing)).count true = 12 :=
  ⟨contacts.paths.2,FrozenBinderWitness.endpoint.1,by decide +kernel⟩

theorem result (tr : MaximalRun (Unlabelled fires) LampingFrozenAdmission.seed out) :
    ∃ r, out = some (89,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 := by
  obtain ⟨r,fin,eq⟩ := contacts.maximal closed tr
  have bare := eq ▸ FrozenBinderWitness.endpoint.2.2
  refine ⟨r,FrozenBinderWitness.endpoint.1 ▸ fin,?_⟩
  intro v
  change RetainedRoot.atRoot (graphOf r.net) _ v ↔ v = numeral 9
  simp [RetainedRoot.atRoot,bare,eq_comm]

end Frozen

namespace Eager
open InputGraphMeetingExamples.EagerChurch (g k)
open LampingChurchSchedules (seed)

private theorem tests : ∀ i : Fin 6, test g (k i) (decide (2 ≤ i.val)) = true := by decide +kernel

theorem schedules : SourceAllowedRuns.AgreesFrom seed fires WindowedChurchSchedules.checked := by
  intro n r pre f u
  have old := BinderAndSubtreeExamples.Eager.schedules (f := f) (s := u) pre
  constructor
  · rintro ⟨⟨o,edge⟩,why⟩
    refine ⟨⟨o,edge⟩,fun b paid => ?_⟩
    obtain ⟨i,named,_,_,allowed⟩ := WindowedChurchSchedules.waiting pre (SourcePrefixReplay.fan_active edge paid)
    have pick := (SharedInputGraphSpec.named reports named).mp (why b paid)
    rcases (SharedInputGraphSpec.selects_add ..).mp pick with earlier | copied
    · have original := (SharedInputGraphSpec.named base named).mpr earlier
      apply (old.mp ⟨⟨o,edge⟩,?_⟩).2 b paid
      intro d bit
      cases Option.some.inj (paid.symm.trans bit)
      exact original
    · obtain ⟨fs,tr,_⟩ := pre.labels
      have input : r.initialNet = g := RefState.initialNet_of_steps (LampingChurchSchedules.traces.mp
        ((SharedInputChurch.exchange.traces .nil).mp ((WindowedChurchSchedules.exchange.traces .nil).mp tr))).steps
      exact (allowed b).mpr (sound (tests i) (input ▸ copied))
  · intro rd
    obtain ⟨raw,why⟩ := old.mpr rd
    refine ⟨raw,fun d bit => ?_⟩
    obtain ⟨xs,w,⟨key,named,table⟩,sel⟩ := why d bit
    exact ⟨xs,w,⟨key,named,Or.inl table⟩,sel⟩

theorem result (tr : MaximalRun (Unlabelled fires) seed out) :
    ∃ r, out = some (36,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 :=
  WindowedChurchSchedules.result (schedules.maximal.mp tr)

/-- The native source-admitted execution and the physical implementation
    replay exactly the same 36 core interactions, with no manager charges. -/
theorem physical :
    let fs := TwoCommReadbackExample.frames
    Schedule.Trace fires fs seed TwoCommReadbackExample.reference ∧
    Schedule.Trace (Fire GroupedRequestMachine.machine) (fs.map GroupedReferenceProjection.charge)
      (graphOf (GroupedRequestMachine.init TwoCommReadbackExample.eager source)) (graphOf TwoCommReadbackExample.stopped) ∧
    fs.length = 36 ∧ fs.filterMap (·.action.pairing) = [false,false,true,true,true,true] ∧
    (fs.map GroupedReferenceProjection.charge).all (fun c => c.commit.isSome && c.managers == 0) = true := by
  refine ⟨(schedules.traces .nil).mpr ((WindowedChurchSchedules.exchange.traces .nil).mpr
    ((SharedInputChurch.exchange.traces .nil).mpr LampingChurchSchedules.completed.1)),
    TwoCommReadbackExample.physical,TwoCommReadbackExample.charges⟩

end Eager
end S8S10.PortOrigin.CopiedReturnChurch
