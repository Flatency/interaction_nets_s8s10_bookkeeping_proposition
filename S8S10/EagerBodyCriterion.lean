import S8S10.EagerBodyObservation

namespace S8S10.PortOrigin.EagerBodyCriterion

open EagerBodyObservation
open GroupedEagerResidualGap (seed g producer atStep stop)
open GroupedSelfLive (src nf closed)
open HiddenCutGap (eager)
open SourceReportSchedules (Reports Selects reader)
open Schedule (Trace MaximalRun Unlabelled)
open SourceTableSemantics (Fires)
open GroupedResidualCertificate (entry)
open TerminalReportTables (Decisions)
open ResidualRequestReadback (observation)
open FrontCopyFanHistory (compareRequests)

set_option maxRecDepth 100000

/-- The original coverage and terminal requirements restricted to a single
    input. A reader being stuck with two active principal ports is not a
    native halt. No consistency or normalization hypothesis is needed. -/
structure InputSound (D : Reports) (A : Placement) (t : Term) (obs : ReferenceObservation) : Prop where
  covered : SourceTableReference.Covered (reader D) A t
  sound : ∀ {fs z}, Trace (Fires (reader D) t) fs (refInit A t) z → NoActivePair nativeSignature z.net →
    ∃ v, obs.denotes z v ∧ LampingProjection.LampingResult t v

def Choices (D : Reports) := (∀ b, Selects D src g GroupedSelfLive.pair b ↔ b = false) ∧
  (∀ b, Selects D src g producer b ↔ b = true)

private theorem earlier (read : InputSound D eager src observation) :
    ∀ b, Selects D src g GroupedSelfLive.pair b ↔ b = false := by
  have pre : Trace (Fires (reader D) src) (atStep 12).past.reverse seed (atStep 12) := by
    apply permit (GroupedEagerResidualGap.native 12)
    change ∀ e ∈ events (atStep 12), _
    simp [first_empty]
  obtain ⟨bit,yes⟩ := read.covered pre (show HistoryOracle.LiveFan (atStep 12) 26 37 by decide +kernel)
  rw [SharedInputGraphSpec.named _ GroupedEagerResidualGap.first_at.1,RefState.initialNet_of_steps (GroupedEagerResidualGap.native 12).steps] at yes
  have no (bad : Selects D src g GroupedSelfLive.pair true) : False := by
    have path : Trace (Fires (reader D) src) wrongFirst.past.reverse seed wrongFirst := by
      apply permit (native ann 20)
      intro e mem
      rw [show (TraceSourceJoin.contacts [] wrongFirst.past.reverse).map entry = _ from ann_sites,List.mem_singleton] at mem
      subst e
      exact ⟨_,rfl,bad⟩
    obtain ⟨v,root,_⟩ := read.sound path stops.1
    exact no_first v root
  have must : bit = false := by cases bit <;> first | rfl | exact (no yes).elim
  subst bit
  intro b
  cases b with
  | false => exact iff_of_true yes rfl
  | true => exact iff_of_false no (by decide)

private theorem later (read : InputSound D eager src observation) (first : Selects D src g GroupedSelfLive.pair false) :
    ∀ b, Selects D src g producer b ↔ b = true := by
  have pre : Trace (Fires (reader D) src) stop.past.reverse seed stop := by
    apply permit (GroupedEagerResidualGap.native 13)
    intro e mem
    rw [show (TraceSourceJoin.contacts [] stop.past.reverse).map entry = _ from second_pre,List.mem_singleton] at mem
    subst e
    exact ⟨_,rfl,first⟩
  obtain ⟨bit,yes⟩ := read.covered pre GroupedEagerResidualGap.live
  rw [SharedInputGraphSpec.named _ GroupedEagerResidualGap.named,RefState.initialNet_of_steps (GroupedEagerResidualGap.native 13).steps] at yes
  have no (bad : Selects D src g producer false) : False := by
    have path : Trace (Fires (reader D) src) wrongSecond.past.reverse seed wrongSecond := by
      apply permit (native comm 30)
      intro e mem
      rw [show (TraceSourceJoin.contacts [] wrongSecond.past.reverse).map entry = _ from comm_sites] at mem
      rcases List.mem_cons.mp mem with h|h
      · subst e; exact ⟨_,rfl,first⟩
      · cases List.mem_singleton.mp h; exact ⟨_,rfl,bad⟩
    obtain ⟨v,root,_⟩ := read.sound path stops.2.1
    exact no_second v root
  have must : bit = true := by cases bit <;> first | rfl | exact (no yes).elim
  subst bit
  intro b
  cases b with
  | true => exact iff_of_true yes rfl
  | false => exact iff_of_false no (by decide)

theorem necessary (read : InputSound D eager src observation) : Choices D :=
  ⟨earlier read,later read ((earlier read _).mpr rfl)⟩

theorem certificate (choices : Choices D) : Decisions D eager src good.past.reverse good := by
  refine ⟨⟨_,native compareRequests 24⟩,stops.2.2,?_⟩
  intro c mem
  have read : entry c ∈ events good := List.mem_map_of_mem mem
  rw [good_sites] at read
  rcases List.mem_cons.mp read with h | h
  · exact ⟨_,congrArg Prod.fst h,fun b => (choices.1 b).trans (by rw [show c.answer = false from congrArg Prod.snd h])⟩
  · obtain h := List.mem_singleton.mp h
    exact ⟨_,congrArg Prod.fst h,fun b => (choices.2 b).trans (by rw [show c.answer = true from congrArg Prod.snd h])⟩

theorem maximal (choices : Choices D) (tr : MaximalRun (Unlabelled (Fires (reader D) src)) seed out) :
    ∃ z, out = some (24,z) ∧ ∀ v, observation.denotes z v ↔ v = nf := by
  obtain ⟨z,fin,graph⟩ := (certificate choices).maximal closed tr
  refine ⟨z,by simpa only [List.length_reverse,costs.2.2] using fin,fun v => ?_⟩
  change RetainedRoot.atRoot _ _ _ ↔ _
  simp [RetainedRoot.atRoot,graph,root,eq_comm]

/-- For this placement the two answers are forced separately by the
    retained observation and native continuations. This equivalence is
    independent of the source decoder used to populate the two sites. -/
theorem input_iff : InputSound D eager src observation ↔ Choices D := by
  refine ⟨necessary,fun choices => ⟨?_,?_⟩⟩
  · intro fs r p n path live
    have cert := certificate choices
    have pre := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees closed)).mp path.steps
    obtain ⟨c,mem,k,orig,now⟩ := cert.enabled closed pre live
    obtain ⟨_,id,ok⟩ := cert.choices c mem
    cases Option.some.inj (orig.symm.trans id)
    exact ⟨c.answer,(SharedInputGraphSpec.named _ now).mpr ((RefState.initialNet_of_steps pre).symm ▸ (ok c.answer).mpr rfl)⟩
  · intro fs z path end_
    have halt : Schedule.Terminal (Unlabelled (Fires (reader D) src)) z := by
      rintro v ⟨f,⟨b,e⟩,_⟩
      exact (ref_terminal_iff (fun _ _ _ => b) _).mpr end_ v ⟨f,e⟩
    obtain ⟨out,fin,read⟩ := maximal choices (.finite path.steps halt)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj fin)
    exact ⟨nf,(read _).mpr rfl,(LampingProjection.lampingResult_iff closed).mpr GroupedSelfLive.normalized⟩

end S8S10.PortOrigin.EagerBodyCriterion
