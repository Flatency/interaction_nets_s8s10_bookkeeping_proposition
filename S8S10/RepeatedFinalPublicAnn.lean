import S8S10.RepeatedFinalAnnShapes
import S8S10.SeparatedBodyReportUnion

namespace S8S10.PortOrigin.RepeatedFinalPublicAnn
open RepeatedSource (source)
open RepeatedBirthPublicComm (reader closed)
open RepeatedFinalAnnShapes
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- No crossed binding exists in any original raw report at either actual
remaining contact. This proof does not assume that ANN was selected. -/
theorem no_raw_cross (b : Bool) :
    ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw source graph (key b) :=
  SeparatedBodyReportUnion.no_cross closed
    ⟨no_return b,no_identity b,no_native b,no_birth b,no_copy b,no_window b,
      no_input b,no_residual b,no_eager b⟩
    (positive_origin b) (negative_origin b) (decoded b) (history_decoded b)
    (lexical b) (separated b)

theorem raw_ann (b : Bool) :
    SourceReportSchedules.Selects GeneralPortReference.raw source graph (key b) true := by
  refine ⟨script b,rows b,?_,(diagonal_report b).2⟩
  exact .inl (.inr (.inl (diagonal_report b).1))

theorem confirmed_ann (b : Bool) :
    SourceReportSchedules.Selects GeneralPortReference.meaning source graph (key b) true :=
  PositiveReportSupport.ann_iff.mpr ⟨raw_ann b,no_raw_cross b⟩

/-- Complete producer names are calculated from the exact retained history,
not supplied by an assigned key or selected pairing. -/
def complete (b : Bool) := (CompleteMeetingKeys.key source (state b) (positiveId b) (negativeId b)).get
  (by cases b <;> decide +kernel)
theorem complete_named (b : Bool) :
    CompleteMeetingKeys.key source (state b) (positiveId b) (negativeId b) = some (complete b) :=
  (Option.some_get _).symm

theorem public_choice (b : Bool) :
    SourceTableSemantics.Justifies reader source (state b) (positiveId b) (negativeId b) true := by
  simp only [SourceTableSemantics.Justifies,reader,CompleteKeyReference.report_iff (complete_named b),
    SourceReportSchedules.reader,named,Option.some.injEq,exists_eq_left',actual_initial]
  exact confirmed_ann b

def move (b : Bool) : Trace.Move := ⟨positiveId b,negativeId b,.dupPos,.dupNeg⟩
def frame (b : Bool) := RepeatedSuffixCandidate.frame (state b) (move b)
def after (b : Bool) := RepeatedSuffixCandidate.advance (state b) (move b)

theorem public_ann (b : Bool) :
    SourceTableSemantics.Fires reader source (state b) (frame b) (after b) := by
  have live : ActiveAt nativeSignature (state b).net (positiveId b) (negativeId b) .dupPos .dupNeg := by
    unfold ActiveAt Net.HasWire
    cases b <;> decide +kernel
  have edge : RefFire (fun _ _ _ => true) (state b) (frame b) (after b) := .fire live (by rfl)
  apply SourceTableSemantics.of_justified edge
  intro bit hit
  change some true = some bit at hit
  cases hit
  exact public_choice b

/-- Identify the actual pre-states in the unchanged suffix, not merely the
numeric IDs of its pending requests. -/
theorem requests_actual : RepeatedSuffixCandidate.requests RepeatedSecondPublicAnn.after
    RepeatedSuffixCandidate.moves.tail.tail = [(state false,58,59),(state true,65,66)] := rfl

theorem all_reports : RepeatedSuffixCandidate.RemainingReports := by
  apply RepeatedSecondPublicAnn.remaining_reports_iff.mpr
  intro x mem
  rw [requests_actual] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact public_choice false
  · obtain rfl := List.mem_singleton.mp mem
    exact public_choice true

/-- Ordinary whole-net termination of this exact original compiled Repeated
example, under the unchanged lifted D0 reader, with all reports discharged. -/
theorem ordinary_halt :
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires reader source) fs
      RepeatedTrace.initial RepeatedSuffixCandidate.finish ∧ fs.length = 39 ∧
      Schedule.Terminal (Schedule.Unlabelled (SourceTableSemantics.Fires reader source))
        RepeatedSuffixCandidate.finish :=
  RepeatedSuffixCandidate.ordinary_halt_of_reports all_reports
end S8S10.PortOrigin.RepeatedFinalPublicAnn
