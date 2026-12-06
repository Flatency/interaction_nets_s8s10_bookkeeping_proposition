import S8S10.SeparatedBodyFanGate
import S8S10.NativeCheckpointCoverage
import S8S10.CompleteKeySpecification

namespace S8S10.PortOrigin.RepeatedOrdinaryClause
open RepeatedSource (source)
open RepeatedSuffixCandidate (finish normalForm)
open RepeatedBirthPublicComm (reader closed)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
abbrev reports := CompleteKeyReference.lift GeneralPortReference.meaning
def frames := finish.past.reverse

theorem public_trace : Schedule.Trace (SourceTableSemantics.Fires reader source)
    frames (refInit RepeatedTrace.placement source) finish := by
  obtain ⟨fs,run,_,_⟩ := RepeatedFinalPublicAnn.ordinary_halt
  obtain ⟨o,native⟩ := FiniteNativeReplay.fixed run
  have hist : frames = fs := by
    simp [frames,FixedReference.past_of_trace native,RepeatedTrace.initial]
  exact hist ▸ run

theorem length : frames.length = 39 := by decide +kernel

theorem halt : CompleteKeySpecification.Halt reports RepeatedTrace.placement source frames finish :=
  ⟨public_trace,RepeatedSuffixCandidate.no_active_finish⟩

theorem uncovered : NativeCheckpointCoverage.covered frames = false := by decide +kernel

theorem reads : ReadsRoot finish.net normalForm := ⟨8,RepeatedSuffixCandidate.finish_read⟩

theorem quotient (seen : ReadsRoot finish.net v) : Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  have same := ReadsRoot.unique reads seen
  rw [← same]
  exact (Term.churchRosser source normalForm).mpr
    ⟨normalForm,RepeatedSuffixCandidate.source_normal.1,.refl _⟩

/-- The original ordinary obligation on this actual public trace. All its
premises are witnessed, including whole-net passivity and failed coverage. -/
theorem ordinary_clause : source.Closed ∧
    CompleteKeySpecification.Halt reports RepeatedTrace.placement source frames finish ∧
    frames.length = 39 ∧ NoActivePair nativeSignature finish.net ∧
    NativeCheckpointCoverage.covered frames = false ∧ ReadsRoot finish.net normalForm ∧
    ∀ v, ReadsRoot finish.net v → Quot.mk Term.Beta source = Quot.mk Term.Beta v :=
  ⟨closed,halt,length,RepeatedSuffixCandidate.no_active_finish,uncovered,reads,fun _ => quotient⟩
end S8S10.PortOrigin.RepeatedOrdinaryClause
