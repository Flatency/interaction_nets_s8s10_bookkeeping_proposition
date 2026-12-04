import S8S10.SparseBindingEvidence
import S8S10.SparseForkSeparation
import S8S10.FrozenSevenContacts
import S8S10.BodyReferenceLimits

namespace S8S10.PortOrigin.SparseReferenceSchedules

open GroupedSelfLive (src nf closed)
open SourceReportSchedules (Reports Selects reader)
open SourceTableSemantics (Fires Justifies)
open PositiveReportSupport (confirmed OffDiagonal)
open SparseBindingEvidence (allRows)
open GroupedConservativeGap (missing WindowSite)
open GroupedConservativeAudit (g)
open Source (Addr)
open FiniteSourceHistory (initial)
open ProducerBindingTransport (Key)
open Schedule (MaximalRun Unlabelled Trace)

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- Combine the two observations before confirmation. There is no priority
    test on either reader and no check of whether the old policy would halt. -/
abbrev raw := DescendantWindowSpec.add BodyReportExtension.raw allRows
abbrev meaning := confirmed raw

/-- A sufficient check for absence of a crossing wire on *every* source
    development. The exhaustive check only returns true if it never cuts
    off an unexplored successor. Fuel is not a premise on the histories. -/
def apart (t : Term) (net : Net Tag) (key : Key) (fuel : Nat) : Bool :=
  (GroupedLambdaSockets.fromKey net key).all fun k => FiniteSourceHistory.check (fun s =>
    (SparseGroupedSource.wires t s k false true).isEmpty && (SparseGroupedSource.wires t s k true false).isEmpty)
    fuel (initial t)

theorem no_cross (yes : apart t net key fuel = true) : ¬ OffDiagonal allRows t net key := by
  cases eq : GroupedLambdaSockets.fromKey net key with
  | none => exact fun ⟨_,_,rd,_⟩ => SparseBindingEvidence.no_decode eq rd
  | some k =>
    rw [SparseBindingEvidence.off_iff eq]
    rintro ⟨i,j,ne,w,ps,s,ran,hit⟩
    simp only [apart,eq,Option.all_some] at yes
    have chk := Bool.and_eq_true_iff.mp (FiniteSourceHistory.check_sound yes (FiniteSourceHistory.reach_of_run ran))
    cases i <;> cases j <;> first | contradiction | simp [List.isEmpty_iff.mp chk.1] at hit | simp [List.isEmpty_iff.mp chk.2] at hit

theorem old (old_ : Selects BodyReportExtension.meaning t net key d)
    (safe : d = true → ¬ OffDiagonal allRows t net key) :
    ∀ b, Selects meaning t net key b ↔ b = d := by
  have kept := (ReportUnionTrace.old_choice old_).mpr safe
  exact fun b => ⟨fun h => PositiveReportSupport.consistent raw h kept,fun eq => eq ▸ kept⟩

theorem empty_old (b : Bool) : ¬ BodyReportExtension.raw src g (missing b) ps w := by
  have off : EagerBodyPins.decode g (missing b) = none := Option.isNone_iff_eq_none.mp (by cases b <;> decide +kernel)
  exact fun h => GroupedConservativeGap.no_report b ((BodyReportExtension.raw_at_old off).mp h)

theorem fresh (b : Bool) : Selects meaning src g (missing b) d ↔ d = true := by
  have eq : ∀ ps w, raw src g (missing b) ps w ↔ allRows src g (missing b) ps w :=
    fun _ _ => or_iff_right (empty_old b)
  have selected : Selects (confirmed allRows) src g (missing b) true := by
    apply (SparseBindingEvidence.ann_certified (SparseGroupedSource.decoded b)).mpr
    exact ⟨⟨SparseGroupedSource.script,SparseGroupedSource.table b,SparseGroupedSource.evidence b,
      by cases b <;> decide +kernel⟩,fun i j diff => SparseForkSeparation.frozen_certified b diff⟩
  have choice : Selects (confirmed allRows) src g (missing b) d ↔ d = true :=
    ⟨fun h => PositiveReportSupport.consistent allRows h selected,fun e => e ▸ selected⟩
  simpa only [SourceReportSchedules.Selects,meaning,ConfirmedLampingSpec.confirmed_congr eq] using choice

theorem frozen_choices : FrozenSevenContacts.Choices meaning := by
  intro site b
  cases site with
  | first =>
    have initial := GroupedConservativeAudit.first_comm
    have base := (BodyReportExtension.preserves closed ⟨_,initial⟩).mpr initial
    exact old base (fun h => Bool.noConfusion h) b
  | window w =>
    have before := (GroupedConservativeGap.window_choice w).mpr rfl
    have base := (BodyReportExtension.preserves closed ⟨_,before⟩).mpr before
    apply old base _ b
    intro _
    cases w with
    | nested =>
      rw [SparseBindingEvidence.off_iff SparseForkSeparation.nested_decoded]
      exact fun ⟨_,_,ne,z,h⟩ => SparseForkSeparation.nested_off_wire ne z h
    | left | right | final_ => exact no_cross (fuel := 0) (by decide +kernel)
  | missing side => exact fresh side

theorem frozen_certificate : TerminalReportTables.Decisions meaning allLAPP src
    (GroupedConservativeAudit.frames 61) (GroupedConservativeAudit.atStep 61) :=
  (FrozenSevenContacts.certificate_iff _).mpr frozen_choices

theorem frozen_covered : SourceTableReference.Covered (reader meaning) allLAPP src := FrozenSevenContacts.covered frozen_choices

theorem frozen (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedConservativeAudit.seed out) :
    ∃ z, out = some (61,z) ∧ graphOf z.net = graphOf (GroupedConservativeAudit.atStep 61).net ∧
      Readback.graphRoot? (graphOf z.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ LampingProjection.LampingResult src v :=
  FrozenSevenContacts.maximal frozen_choices run

theorem eager_choices : EagerBodyCriterion.Choices meaning :=
  ⟨old ((EagerBodyReports.choices.1 false).mpr rfl) (fun h => Bool.noConfusion h),
    old ((EagerBodyReports.choices.2 true).mpr rfl) (fun _ => no_cross (fuel := 0) (by decide +kernel))⟩

theorem eager (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedEagerResidualGap.seed out) :
    ∃ z, out = some (24,z) ∧ ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = nf := EagerBodyCriterion.maximal eager_choices run

theorem mixed_choices : GroupedResidualCertificate.Choices meaning := by
  obtain ⟨first,rest⟩ := (GroupedResidualCertificate.certificate_iff _).mp BodyReportRegression.mixed_certificate
  exact ⟨old ((first _).mpr rfl) (fun h => Bool.noConfusion h),fun b =>
    old ((rest b _).mpr rfl) (fun _ => no_cross (fuel := 0) (by cases b <;> decide +kernel))⟩

theorem mixed (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedSelfConsequences.seed out) :
    ∃ z, out = some (37,z) ∧ Readback.graphRoot? (graphOf z.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = nf := GroupedResidualCertificate.maximal mixed_choices run

/-- The four-step mixed example is outside the new observation's native
    port shape. Its earlier failure still applies without any depth bound. -/
theorem gate_gap (d : Bool) : ¬ Justifies (reader meaning) src BodyPlacementGap.stop 18 22 d := by
  have off : GroupedLambdaSockets.fromKey BodyPlacementGap.g BodyPlacementGap.producer = none := by decide +kernel
  rw [SharedInputGraphSpec.named _ BodyPlacementGap.live.2,RefState.initialNet_of_steps (BodyPlacementGap.native (fun _ _ _ => false)).steps]
  intro hit
  rcases (SharedInputGraphSpec.selects_add BodyReportExtension.raw allRows).mp (PositiveReportSupport.forget hit) with before | extra
  · exact BodyPlacementGap.no_raw_choice closed (Readback.graphInput_compile BodyPlacementGap.place closed) BodyPlacementGap.blocked before
  · obtain ⟨_,_,rd,_⟩ := extra
    exact SparseBindingEvidence.no_decode off rd

theorem mixed_no_halt : ¬ ∃ fs z, NativeHaltCriterion.NativeHalt meaning BodyPlacementGap.place src fs z :=
  NativeHaltCriterion.no_halt_of_missing (PositiveReportSupport.consistent raw) closed
    (BodyPlacementGap.prefix_ (reader meaning)) BodyPlacementGap.live.1 gate_gap

/-- The older structural test explicitly excludes the grouped front
    decoder. It therefore excludes the new partial and full observations
    on arbitrary compiled inputs as well. -/
theorem still_missing (ct : t.Closed) (input : Readback.graphInput? (graphOf net) = some t)
    (test : BodyPlacementGap.unsupported t net key = true) : ¬ Selects meaning t net key d := by
  have off : GroupedLambdaSockets.fromKey net key = none := by
    simp only [BodyPlacementGap.unsupported,Bool.and_eq_true,Option.isNone_iff_eq_none] at test
    exact test.1.1.1.1.1.1.2
  intro allowed
  rcases (SharedInputGraphSpec.selects_add BodyReportExtension.raw allRows).mp (PositiveReportSupport.forget allowed) with a | b
  · exact BodyPlacementGap.no_raw_choice ct input test a
  · obtain ⟨_,_,rd,_⟩ := b; exact SparseBindingEvidence.no_decode off rd

theorem mixed_family_gap (marks : BodyPlacementAudit.expected A = true) :
    ∃ fs p n, fs.length ≤ 5 ∧ Trace (Fires (reader meaning) src) fs (refInit A src) (BodyPlacementAudit.finalState A) ∧
      HistoryOracle.LiveFan (BodyPlacementAudit.finalState A) p n ∧
      ∀ b, ¬ Justifies (reader meaning) src (BodyPlacementAudit.finalState A) p n b := by
  obtain ⟨fs,len,path⟩ := BodyPlacementAudit.legal (reader meaning) A
  obtain ⟨p,n,live,here⟩ := (BodyPlacementAudit.found_iff _).mp ((BodyPlacementAudit.classification A).1.trans marks)
  refine ⟨fs,p,n,len,path,live,fun b => ?_⟩
  rw [SharedInputGraphSpec.named _ here,DynamicCopyExtension.initial_on_trace path]
  exact still_missing closed (Readback.graphInput_compile A closed) ((BodyPlacementAudit.classification A).2 marks)

theorem mixed_family_no_halt (marks : BodyPlacementAudit.expected A = true) :
    ¬ ∃ fs z, NativeHaltCriterion.NativeHalt meaning A src fs z := by
  obtain ⟨_,_,_,_,path,live,off⟩ := mixed_family_gap marks
  exact NativeHaltCriterion.no_halt_of_missing (PositiveReportSupport.consistent raw) closed path live off

/-- The failing mixed placements violate coverage. There is no
    completeness requirement for normalizing inputs at these placements. -/
theorem no_reference (obs : ReferenceObservation) :
    ¬ ∃ o, ReachableSourceReference.Represents (reader meaning) ReachableSourceReference.closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired (reader meaning)) o obs := by
  intro good
  have contract := (NativeHaltCriterion.reference_iff raw obs).mp good
  obtain ⟨d,hit⟩ := contract.covered BodyPlacementGap.place src closed
    (BodyPlacementGap.prefix_ (reader meaning)) BodyPlacementGap.live.1
  exact gate_gap d hit

end S8S10.PortOrigin.SparseReferenceSchedules
