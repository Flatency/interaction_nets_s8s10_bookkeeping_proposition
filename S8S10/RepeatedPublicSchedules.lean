import S8S10.CompleteKeyTerminalSchedules
import S8S10.RepeatedFinalPublicAnn

namespace S8S10.PortOrigin.RepeatedPublicSchedules
open RepeatedSource (source)
open RepeatedBirthPublicComm (reader)
open Schedule (Trace Steps Unlabelled MaximalRun)

abbrev reports := CompleteKeyReference.lift GeneralPortReference.meaning
noncomputable abbrev policy := CompleteKeyDecisions.fixed reports RepeatedTrace.placement source

/-- Confirmation gives uniqueness, without claiming existence at arbitrary keys. -/
theorem coherent : CompleteKeyTerminalSchedules.Coherent reports source := by
  intro g key a b left right
  obtain ⟨xs,w,⟨old,found,rd⟩,pick⟩ := left
  obtain ⟨ys,z,⟨other,found',rd'⟩,pick'⟩ := right
  cases Option.some.inj (found.symm.trans found')
  exact PositiveReportSupport.consistent GeneralPortReference.raw ⟨xs,w,rd,pick⟩ ⟨ys,z,rd',pick'⟩

/-- The same 39 frames, endpoints and history are replayed under the fixed
policy, not a newly chosen physical schedule. -/
theorem fixed_trace : ∃ fs, Trace (RefFire policy) fs RepeatedTrace.initial
    RepeatedSuffixCandidate.finish ∧ fs.length = 39 := by
  obtain ⟨fs,cert,len,_⟩ := RepeatedFinalPublicAnn.ordinary_halt
  exact ⟨fs,CompleteKeyTerminalSchedules.replay coherent cert,len⟩

/-- Equality of the original public and fixed-policy steps on every already
public prefix of this exact compiled input. -/
theorem agrees : SourceAllowedRuns.AgreesFrom RepeatedTrace.initial
    (RefFire policy) (SourceTableSemantics.Fires reader source) := by
  obtain ⟨fs,cert,_,_⟩ := RepeatedFinalPublicAnn.ordinary_halt
  exact CompleteKeyTerminalSchedules.agrees coherent RepeatedTrace.wellFormed.1 cert
    RepeatedSuffixCandidate.no_active_finish

/-- Every waiting fan on every public prefix has actual original D0 permission
for the fixed bit. This includes sites that the prefix has not yet fired. -/
theorem waiting_covered
    (pre : Steps (Unlabelled (SourceTableSemantics.Fires reader source)) k RepeatedTrace.initial r)
    (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    SourceTableSemantics.Justifies reader source r p n (policy r p n) := by
  obtain ⟨fs,cert,_,_⟩ := RepeatedFinalPublicAnn.ordinary_halt
  have full := CompleteKeyTerminalSchedules.replay coherent cert
  have fixedPre := SourceAllowedRuns.AgreesFrom.prefixes agrees |>.mpr pre
  exact CompleteKeyTerminalSchedules.covered RepeatedTrace.wellFormed.1 cert full
    ((ref_terminal_iff _ _).mpr RepeatedSuffixCandidate.no_active_finish) fixedPre live

/-- No public schedule can execute more than 39 native edges. -/
theorem prefix_bound
    (pre : Steps (Unlabelled (SourceTableSemantics.Fires reader source)) k RepeatedTrace.initial r) : k ≤ 39 := by
  obtain ⟨fs,full,len⟩ := fixed_trace
  have fixedPre := SourceAllowedRuns.AgreesFrom.prefixes agrees |>.mpr pre
  have bound := TotalProducerPolicy.prefix_bound
    (g := compileRoot RepeatedTrace.placement source)
    (base := CompleteKeyTerminalSchedules.seed RepeatedTrace.placement source)
    (choose := CompleteKeyDecisions.choose reports source (compileRoot RepeatedTrace.placement source))
    RepeatedTrace.wellFormed.1 full
    ((ref_terminal_iff _ _).mpr RepeatedSuffixCandidate.no_active_finish) fixedPre
  simpa only [len] using bound

/-- There is no infinite original public execution from this input. -/
theorem no_infinite : ¬ Schedule.InfiniteRun
    (Unlabelled (SourceTableSemantics.Fires reader source)) RepeatedTrace.initial := by
  intro run
  obtain ⟨u,pre⟩ := run.prefixOfLength 40
  have bound := prefix_bound pre
  omega

/-- Every maximal schedule of the original public D0 terminates in exactly
39 native interactions with the same whole graph, modulo graph equivalence.
Neither fairness nor a global Determined hypothesis is present. -/
theorem all_schedules
    (run : MaximalRun (Unlabelled (SourceTableSemantics.Fires reader source)) RepeatedTrace.initial out) :
    ∃ u, out = some (39,u) ∧ graphOf u.net = graphOf RepeatedSuffixCandidate.finish.net := by
  obtain ⟨fs,cert,len,_⟩ := RepeatedFinalPublicAnn.ordinary_halt
  simpa only [len] using CompleteKeyTerminalSchedules.all_schedules coherent RepeatedTrace.wellFormed.1
    cert RepeatedSuffixCandidate.no_active_finish run

/-- Ordinary readback is presentation invariant, so the one checked
endpoint determines what every maximal schedule reads. -/
theorem all_schedules_read
    (run : MaximalRun (Unlabelled (SourceTableSemantics.Fires reader source)) RepeatedTrace.initial out) :
    ∃ u, out = some (39,u) ∧ ReadsRoot u.net RepeatedSuffixCandidate.normalForm ∧
      ∀ v, ReadsRoot u.net v → Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  obtain ⟨u,outcome,graph⟩ := all_schedules run
  have atFinish : GraphReadsRoot (graphOf RepeatedSuffixCandidate.finish.net)
      RepeatedSuffixCandidate.normalForm := ⟨8,RepeatedSuffixCandidate.finish_read⟩
  have here : GraphReadsRoot (graphOf u.net) RepeatedSuffixCandidate.normalForm := graph.symm ▸ atFinish
  have reads : ReadsRoot u.net RepeatedSuffixCandidate.normalForm := here
  refine ⟨u,outcome,reads,?_⟩
  intro v seen
  rw [← ReadsRoot.unique reads seen]
  exact (Term.churchRosser source RepeatedSuffixCandidate.normalForm).mpr
    ⟨_,RepeatedSuffixCandidate.source_normal.1,.refl _⟩
end S8S10.PortOrigin.RepeatedPublicSchedules
