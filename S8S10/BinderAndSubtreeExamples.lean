import S8S10.BinderReturnReference
import S8S10.FrozenBinderWitness
import S8S10.WindowedChurchSchedules
import S8S10.LoopingCaptureSite

namespace S8S10.PortOrigin.BinderAndSubtreeExamples

open TwoCommReadbackExample (source closed numeral)
open BinderAndSubtreeReports (audit)
open BinderSubtreeReference (known)
open BinderReturnReference (reports possible)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires Justifies)
open ProducerBindingTransport (key)
open Source (Addr)
open Schedule (Unlabelled MaximalRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private def scripts : List (List Addr × Addr) := [([],[]),([[]],[.body])]
abbrev fires := Fires (reader reports) source

namespace Frozen
open FrozenBinderWitness (g event id fs sites count)
private theorem checks : ∀ i : Fin 18, known source g (id i) = true ∧
    audit source g (id i) scripts (event i).answer = true ∧
    (possible source g (id i)).all (· == (event i).answer) = true := by decide +kernel

theorem contacts : TerminalReportTables.Decisions reports allLAPP source fs FrozenBinderWitness.stop := by
  refine ⟨FrozenBinderWitness.raw,FrozenBinderWitness.endpoint.2.1,?_⟩
  intro c mem
  obtain ⟨j,within,eq⟩ := List.mem_iff_getElem.mp (show c ∈ sites from mem)
  let i : Fin 18 := ⟨j,by simpa only [count] using within⟩
  have ident : event i = c := eq
  subst c
  exact ⟨id i,FrozenBinderWitness.named i,fun _ => BinderReturnReference.agree closed (fun _ =>
    (BinderSubtreeReference.known_iff closed (checks i).1).trans
      (BinderAndSubtreeReports.audited closed (checks i).2.1)) (checks i).2.2⟩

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
private theorem checks : ∀ i : Fin 6, known source g (k i) = true ∧
    audit source g (k i) scripts (decide (2 ≤ i.val)) = true ∧
    (possible source g (k i)).all (· == decide (2 ≤ i.val)) = true := by decide +kernel

theorem schedules : SourceAllowedRuns.AgreesFrom LampingChurchSchedules.seed fires WindowedChurchSchedules.checked := by
  intro n r pre f u
  obtain ⟨fs,tr,_⟩ := pre.labels
  have input : r.initialNet = g := RefState.initialNet_of_steps (LampingChurchSchedules.traces.mp
    ((SharedInputChurch.exchange.traces .nil).mp ((WindowedChurchSchedules.exchange.traces .nil).mp tr))).steps
  apply and_congr_right
  rintro ⟨o,edge⟩
  apply forall_congr'; intro d
  apply forall_congr'; intro bit
  obtain ⟨i,id,_,_,allowed⟩ := WindowedChurchSchedules.waiting pre (SourcePrefixReplay.fan_active edge bit)
  rw [SharedInputGraphSpec.named reports id,input]
  exact (BinderReturnReference.agree closed (fun _ => (BinderSubtreeReference.known_iff closed (checks i).1).trans
    (BinderAndSubtreeReports.audited closed (checks i).2.1)) (checks i).2.2).trans (allowed d).symm

theorem result (tr : MaximalRun (Unlabelled fires) LampingChurchSchedules.seed out) :
    ∃ r, out = some (36,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 :=
  WindowedChurchSchedules.result (SourceAllowedRuns.AgreesFrom.maximal schedules |>.mp tr)
end Eager

namespace OpenBranch
open AmbientCaptureReturn (looping)
open LoopingCaptureSite (site)
private theorem closed_ : looping.Closed := by
  simp [looping,AmbientCaptureReturn.input,CaptureBodyReturn.payload,CaptureBodyReturn.obj,
    ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- Already the first relevant contact in this non-normalizing closed
    input disproves coverage by the two binder-socket methods alone.
    The independent existing graph reader supplies the missing exposure. -/
theorem gap : ¬ BinderPortAdmission.Coverage ReachableSourceReference.closedInputs := by
  intro cov
  obtain ⟨tr,live,_⟩ := LoopingCaptureSite.exposed (reader BinderPortAdmission.reports)
  let s : SourceDecisionView.Site (reader BinderPortAdmission.reports) ReachableSourceReference.closedInputs :=
    ⟨_,looping,closed_,_,site,38,34,tr,live⟩
  obtain ⟨k,w,_,id,pred,_⟩ := cov s
  change key site 38 34 = some k at id
  cases Option.some.inj (LoopingCaptureSite.named.symm.trans id)
  have no : (BinderPortExposure.predict looping site.initialNet LoopingCaptureSite.key).isNone := by decide +kernel
  change BinderPortExposure.predict looping site.initialNet LoopingCaptureSite.key = some w at pred
  simp [pred] at no

/-- The unabridged two-method source reader also has no answer here. -/
theorem missing (d : Bool) : ¬ Justifies (reader BinderSocketBirth.combined) looping site 38 34 d := by
  rw [SharedInputGraphSpec.named _ LoopingCaptureSite.named]
  rintro ⟨_,_,rd,_⟩
  exact BinderSubtreeReference.absent (t := looping) (g := site.initialNet) (k := LoopingCaptureSite.key)
    (Option.isNone_iff_eq_none.mp (by decide +kernel)) rd

theorem resolved :
    (∀ v, ¬ looping.NormalFormOf v) ∧
    Schedule.Trace (Fires (reader reports) looping) LoopingCaptureSite.prefix_.1 LoopingCaptureSite.seed site ∧
    HistoryOracle.LiveFan site 38 34 ∧
    ∀ b, Justifies (reader reports) looping site 38 34 b ↔ b = true := by
  obtain ⟨tr,live,_⟩ := LoopingCaptureSite.exposed (reader reports)
  have cert : audit looping site.initialNet LoopingCaptureSite.key [] true = true := by decide +kernel
  have domain_ : known looping site.initialNet LoopingCaptureSite.key = true := by decide +kernel
  have compat : (possible looping site.initialNet LoopingCaptureSite.key).all (· == true) = true := by decide +kernel
  exact ⟨AmbientCaptureReturn.no_nf,tr,live,fun _ => (SharedInputGraphSpec.named reports LoopingCaptureSite.named).trans
    (BinderReturnReference.agree closed_ (fun _ => (BinderSubtreeReference.known_iff closed_ domain_).trans
      (BinderAndSubtreeReports.audited closed_ cert)) compat)⟩

end OpenBranch

end S8S10.PortOrigin.BinderAndSubtreeExamples
