import S8S10.LampingChurchBindings
import S8S10.SourceAllowedRuns
import S8S10.ResidualProducerHistory
import S8S10.ProducerScheduleCoverage

namespace S8S10.PortOrigin.LampingChurchSchedules

open Schedule (Trace Steps Unlabelled Terminal MaximalRun)
open LampingChurchForks (contacts crossing)
open TwoCommReadbackExample (eager source reference frames closed numeral)
open LampingBinderCut (admissible)
open SourceAllowedRuns (Allowed AgreesFrom)
open HistoryOracle (LiveFan)
open ProducerBindingTransport (Same key)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev seed := refInit eager source
abbrev permitted := Allowed (admissible closed)

private abbrev front := FrontCopyFanHistory.compareRequests
private abbrev residual := ResidualRequests.compareRequests

private theorem residual_trace : Trace (RefFire residual) frames seed reference :=
  ResidualRequestReadback.native_frames closed TwoCommReadbackExample.physical_frames

private theorem front_trace : Trace (RefFire front) frames seed reference := by
  have bits : contacts.all fun c => front c.state c.positive c.negative == c.answer := by decide +kernel
  exact (LampingReferenceTraces.replay_iff (LampingReferenceTraces.forget residual_trace)).mpr
    (fun c hc => beq_iff_eq.mp (List.all_eq_true.mp bits c hc))

private theorem halt : Terminal (RefStep front) reference := by
  apply (ReferenceDriver.next_none (o := front)).mp
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

private theorem named : ∀ c ∈ contacts, (key c.state c.positive c.negative).isSome := by
  apply List.all_eq_true.mp
  decide +kernel

private theorem fits_at (hc : c ∈ contacts) (pre : Steps (RefStep front) k seed r)
    (live : LiveFan r p n) (id : Same c.state c.positive c.negative r p n) :
    admissible closed r p n d ↔ d = c.answer := by
  by_cases tail : c ∈ contacts.drop 2
  · have bits : (contacts.drop 2).all (·.answer) := by decide +kernel
    rw [List.all_eq_true.mp bits c tail]
    exact (LampingChurchBindings.last_four tail pre live id).2
  · have parts : contacts = crossing false :: crossing true :: contacts.drop 2 := by rfl
    rcases List.mem_cons.mp (parts ▸ hc : c ∈ crossing false :: crossing true :: contacts.drop 2) with eq | more
    · subst c
      rw [show (crossing false).answer = false by decide +kernel]
      exact LampingChurchBindings.first_two false pre live id
    · rcases List.mem_cons.mp more with eq | impossible
      · subst c
        rw [show (crossing true).answer = false by decide +kernel]
        exact LampingChurchBindings.first_two true pre live id
      · exact (tail impossible).elim

/-- A waiting pair anywhere in any prefix can be identified with a contact
    in the complete witness. Neither the name nor the answer is a premise. -/
theorem classify (pre : Steps (RefStep front) k seed r) (live : LiveFan r p n) :
    ∃ c ∈ contacts, Same c.state c.positive c.negative r p n ∧
      (∀ d, admissible closed r p n d ↔ d = c.answer) ∧
      front r p n = c.answer ∧ residual r p n = c.answer := by
  obtain ⟨c,hc,id⟩ := ProducerScheduleCoverage.matches_live closed front_trace halt named pre live
  obtain ⟨_,original⟩ := TraceSourceJoin.reached .nil front_trace c hc
  obtain ⟨here,fb⟩ := TraceContactCommit.realized front_trace c hc
  obtain ⟨old,new⟩ := ResidualProducerHistory.answers_same closed original pre here live id
  exact ⟨c,hc,id,fun _ => fits_at hc pre live id,new.symm.trans fb,
    old.symm.trans (TraceContactCommit.realized residual_trace c hc).2⟩

private theorem allowed_front : AgreesFrom seed permitted (RefFire front) := by
  intro k r pre f s
  apply SourceAllowedRuns.step_iff
  intro p n live d
  obtain ⟨_,_,_,fits,frontBit,_⟩ := classify pre live
  exact frontBit ▸ fits d

private theorem residual_front : AgreesFrom seed (RefFire residual) (RefFire front) := by
  intro k r pre f s
  have equal (p n : Nat) (live : LiveFan r p n) : front r p n = residual r p n := by
    obtain ⟨_,_,_,_,frontBit,residualBit⟩ := classify pre live
    exact frontBit.trans residualBit.symm
  exact ⟨fun e => OracleTransport.fire e _ equal,fun e => OracleTransport.fire e _ (fun p n l => (equal p n l).symm)⟩

/-- Exact finite executions, including every structural frame and its order.
    The left side consults only source observations and actual geometry. -/
theorem traces : Trace permitted fs seed r ↔ Trace (RefFire residual) fs seed r :=
  (allowed_front.traces .nil).trans (residual_front.traces .nil).symm

/-- The source-permitted relation has a complete run from the translation. -/
theorem completed : Trace permitted frames seed reference ∧ Terminal (Unlabelled permitted) reference := by
  refine ⟨traces.mpr residual_trace,fun s next => ?_⟩
  obtain ⟨f,one⟩ := next
  exact halt s ⟨f,(allowed_front front_trace.steps).mp one⟩

/-- In particular allowing both native patches before checking the source
    observations cannot create a spurious halt at a waiting fan. -/
theorem enabled (pre : Steps (Unlabelled permitted) k seed r) (live : LiveFan r p n) :
    ∃ c ∈ contacts, Same c.state c.positive c.negative r p n ∧
      (∀ d, admissible closed r p n d ↔ d = c.answer) ∧
      ∃ f s, permitted r f s ∧ f.positiveId = p ∧ f.negativeId = n ∧ f.action.pairing = some c.answer := by
  have reached := allowed_front.prefixes.mp pre
  obtain ⟨c,member,id,answer,chosen,_⟩ := classify reached live
  let move : PortOrigin.Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  have one := NativeCoverageTree.next_fire (o := front) (m := move) ((First.mem_moves ..).mpr live)
  exact ⟨c,member,id,answer,_,_,(allowed_front reached).mpr one,rfl,rfl,congrArg some chosen⟩

/-- All maximal source-permitted runs halt and read the Church numeral 9,
    even if the scheduler does not obey a fixed preference function. -/
theorem every_maximal (run : MaximalRun (Unlabelled permitted) seed out) :
    ∃ r, out = some (36,r) ∧ ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = numeral 9 := by
  have standard := residual_front.maximal.mpr (allowed_front.maximal.mp run)
  obtain ⟨r,stop,reads⟩ := TwoCommReadbackExample.every_native_maximal standard
  refine ⟨r,stop,fun v => (reads v).trans ?_⟩
  exact ⟨fun nf => nf.unique TwoCommReadbackExample.normalizes,fun eq => eq ▸ TwoCommReadbackExample.normalizes⟩

end S8S10.PortOrigin.LampingChurchSchedules
