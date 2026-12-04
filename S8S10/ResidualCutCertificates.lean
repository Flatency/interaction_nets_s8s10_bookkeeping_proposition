import S8S10.ResidualCutReference
import S8S10.CopiedReturnChurch
import S8S10.CopiedReturnOmega

namespace S8S10.PortOrigin.ResidualCutCertificates

open ResidualCutReference (base reports old_preserved)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace Steps Unlabelled MaximalRun)
open TerminalReportTables (Decisions)

abbrev prior (t : Term) := Fires (reader base) t
abbrev fires (t : Term) := Fires (reader reports) t

/-- Every old labelled trace has the same frames and endpoints in the union.
    The source may be open and the trace may be a proper prefix. -/
theorem trace (path : Trace (prior t) fs r z) : Trace (fires t) fs r z :=
  SourceTableSemantics.mono_trace (fun ⟨k,name,rd⟩ => ⟨k,name,Or.inl rd⟩) path

/-- Replay a complete certificate verbatim, including both COMM and ANN.
    Every name it uses already has a selected old answer. -/
theorem decisions (ct : t.Closed) (cert : Decisions base A t fs z) : Decisions reports A t fs z := by
  refine ⟨cert.raw,cert.terminal,?_⟩
  intro c mem
  obtain ⟨k,name,law⟩ := cert.choices c mem
  exact ⟨k,name,fun b => (old_preserved ct (Readback.graphInput_compile A ct)
    ⟨c.answer,(law c.answer).mpr rfl⟩).trans (law b)⟩

/-- A selected old decision on an actual waiting pair preserves both
    possible answer predicates at the same pair. -/
theorem at_covered (ct : t.Closed) (input : Readback.graphInput? (graphOf r.initialNet) = some t)
    (has : ∃ d, Justifies (reader base) t r p n d) :
    Justifies (reader reports) t r p n b ↔ Justifies (reader base) t r p n b := by
  obtain ⟨d,xs,w,⟨k,name,rd⟩,pick⟩ := has
  rw [SharedInputGraphSpec.named _ name,SharedInputGraphSpec.named _ name]
  exact old_preserved ct input ⟨d,xs,w,rd,pick⟩

/-- Local old coverage suffices for equality of the step relations on
    every reachable prefix. No reader need be total on other inputs. -/
theorem schedules_of (ct : t.Closed)
    (has : ∀ {m r p n}, Steps (Unlabelled (prior t)) m (refInit A t) r → HistoryOracle.LiveFan r p n →
      ∃ d, Justifies (reader base) t r p n d) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (fires t) (prior t) := by
  intro m r pre f z
  obtain ⟨_,run,_⟩ := pre.labels
  have input : r.initialNet = compileRoot A t := DynamicCopyExtension.initial_on_trace run
  apply and_congr_right
  rintro ⟨_,edge⟩
  apply forall_congr'; intro b
  apply forall_congr'; intro bit
  exact at_covered ct (input ▸ Readback.graphInput_compile A ct) (has pre (SourcePrefixReplay.fan_active edge bit))

theorem schedules (ct : t.Closed) (cert : Decisions base A t fs z) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (fires t) (prior t) := by
  apply schedules_of ct
  intro m r p n pre live
  have path := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees ct)).mp pre
  obtain ⟨c,mem,k,there,here⟩ := cert.enabled ct path live
  obtain ⟨k',same,law⟩ := cert.choices c mem
  cases Option.some.inj (there.symm.trans same)
  refine ⟨c.answer,?_⟩
  rw [SharedInputGraphSpec.named _ here,RefState.initialNet_of_steps path]
  exact (law _).mpr rfl

/-- At a certified input the two readers have the same maximal outcomes,
    including the step count and the entire terminal state. -/
theorem maximal_iff (ct : t.Closed) (cert : Decisions base A t fs z) :
    MaximalRun (Unlabelled (fires t)) (refInit A t) out ↔ MaximalRun (Unlabelled (prior t)) (refInit A t) out :=
  SourceAllowedRuns.AgreesFrom.maximal (schedules ct cert)

theorem maximal (ct : t.Closed) (cert : Decisions base A t fs z)
    (run : MaximalRun (Unlabelled (fires t)) (refInit A t) out) :
    ∃ r, out = some (fs.length,r) ∧ graphOf r.net = graphOf z.net :=
  (decisions ct cert).maximal ct run

namespace Church

open TwoCommReadbackExample (source closed numeral)
open LampingChurchSchedules (seed)

theorem frozen_decisions :
    Decisions reports allLAPP source FrozenBinderWitness.fs FrozenBinderWitness.stop :=
  decisions closed CopiedReturnChurch.Frozen.contacts

theorem frozen (run : MaximalRun (Unlabelled (fires source)) LampingFrozenAdmission.seed out) :
    ∃ r, out = some (89,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 :=
  CopiedReturnChurch.Frozen.result ((maximal_iff closed CopiedReturnChurch.Frozen.contacts).mp run)

/-- The old eager example supplies all six decisions locally on arbitrary
    prefixes. Equality of old step relations lets us use its waiting lemma. -/
theorem eager_schedules : SourceAllowedRuns.AgreesFrom seed (fires source) (prior source) := by
  apply schedules_of closed
  intro j r p n pre live
  have path := (SourceAllowedRuns.AgreesFrom.prefixes CopiedReturnChurch.Eager.schedules).mp pre
  obtain ⟨i,_,_,_,ok⟩ := WindowedChurchSchedules.waiting path live
  let b := decide (2 ≤ i.val)
  let m : S8S10.PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  let o : Oracle := fun _ _ _ => b
  have nat_ := NativeCoverageTree.next_fire (o := o) (m := m) ((First.mem_moves ..).mpr live)
  have paid : WindowedChurchSchedules.checked r (frameOf o r p n .dupPos .dupNeg) (NativeCoverageTree.next o r m) := by
    apply SourceTableSemantics.of_justified nat_
    intro d bit
    exact (ok d).mpr (Option.some.inj bit).symm
  exact ⟨b,((CopiedReturnChurch.Eager.schedules path).mpr paid).2 b rfl⟩

theorem eager (run : MaximalRun (Unlabelled (fires source)) seed out) :
    ∃ r, out = some (36,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 :=
  CopiedReturnChurch.Eager.result ((SourceAllowedRuns.AgreesFrom.maximal eager_schedules).mp run)

theorem frozen_counted :
    Trace (fires source) FrozenBinderWitness.fs LampingFrozenAdmission.seed FrozenBinderWitness.stop ∧
    FrozenBinderWitness.fs.length = 89 ∧ (FrozenBinderWitness.fs.filterMap (·.action.pairing)).count false = 6 ∧
    (FrozenBinderWitness.fs.filterMap (·.action.pairing)).count true = 12 :=
  ⟨frozen_decisions.paths.2,CopiedReturnChurch.Frozen.counted.2⟩

/-- The same eager trace retains its native charges and physical implementation. -/
theorem eager_physical :
    let fs := TwoCommReadbackExample.frames
    Trace (fires source) fs seed TwoCommReadbackExample.reference ∧
    Trace (Fire GroupedRequestMachine.machine) (fs.map GroupedReferenceProjection.charge)
      (graphOf (GroupedRequestMachine.init TwoCommReadbackExample.eager source)) (graphOf TwoCommReadbackExample.stopped) ∧
    fs.length = 36 ∧ fs.filterMap (·.action.pairing) = [false,false,true,true,true,true] ∧
    (fs.map GroupedReferenceProjection.charge).all (fun c => c.commit.isSome && c.managers == 0) = true :=
  ⟨trace CopiedReturnChurch.Eager.physical.1,CopiedReturnChurch.Eager.physical.2⟩

end Church

namespace Omega

open ReferenceExamples (omega)
open OmegaEagerReaderGap (frames endpoint seed eager)
open CopiedReturnOmega (move twice twoFrames)

/-- Both orders of the waiting pair survive, including the initial 11 frames. -/
theorem both_orders (operand : Bool) :
    Trace (fires omega) (frames ++ twoFrames operand) seed (twice operand) :=
  trace (CopiedReturnOmega.both_orders operand)

theorem waiting :
    frames.length = 11 ∧ (TraceSourceJoin.contacts [] frames).map (·.answer) = [false,true,true,false] ∧
    Trace (fires omega) frames seed endpoint ∧
    ∀ z, HistoryOracle.LiveFan endpoint (move z).i (move z).j ∧
      ∀ d, Justifies (reader reports) omega endpoint (move z).i (move z).j d ↔ d = true := by
  obtain ⟨len,bits,path,all_⟩ := CopiedReturnOmega.waiting
  have ct : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  have baseNet : endpoint.initialNet = compileRoot eager omega := DynamicCopyExtension.initial_on_trace path
  refine ⟨len,bits,trace path,fun z => ⟨(all_ z).1,fun d => ?_⟩⟩
  exact (at_covered ct (baseNet ▸ Readback.graphInput_compile eager ct)
    ⟨true,((all_ z).2 true).mpr rfl⟩).trans ((all_ z).2 d)

end Omega

end S8S10.PortOrigin.ResidualCutCertificates
