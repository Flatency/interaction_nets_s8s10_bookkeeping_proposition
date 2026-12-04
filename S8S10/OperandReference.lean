import S8S10.OperandAccess
import S8S10.OperandForkSeparation
import S8S10.GateOperandFront
import S8S10.GateOperandSchedules
import S8S10.SparseReferenceSchedules
import S8S10.SparseCallBindings

namespace S8S10.PortOrigin.OperandReference

open GroupedSelfLive (src closed)
open GateOperandFront (decode)
open SourceReportSchedules (Reports reader Selects)
open PositiveReportSupport (confirmed)
open DescendantWindowSpec (add)
open ProducerBindingTransport (key)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace)
open GateOperandSchedules (inner child)
open BodyPlacementGap (producer place)

abbrev extra : Reports := GateOperandSource.reports GateOperandFront.decode
abbrev raw := add SparseReferenceSchedules.raw extra
abbrev meaning := confirmed raw
abbrev graphRaw := add SparseAccessSpecification.graphRaw (OperandAccess.graphReports GateOperandFront.decode)

/-- Equality of the actual reports includes unsuccessful and partial reads.
    Confirmation therefore quantifies over precisely the same counterevidence. -/
theorem raw_eq (ct : t.Closed) : graphRaw t g k ps w ↔ raw t g k ps w :=
  or_congr (SparseAccessSpecification.raw_eq ct) (OperandAccess.report_iff ct)

theorem same_readers (ct : t.Closed) : reader (confirmed graphRaw) t = reader meaning t := by
  funext r p n ps w; simp only [reader,meaning,ConfirmedLampingSpec.confirmed_congr (fun _ _ => raw_eq ct)]

theorem reference (obs : ReferenceObservation) :
    NativeHaltCriterion.Operational (confirmed graphRaw) obs ↔ NativeHaltCriterion.Operational meaning obs := by
  rw [← NativeHaltCriterion.reference_iff,← NativeHaltCriterion.reference_iff]
  exact ⟨fun ⟨o,h⟩ => ⟨o,ConfirmedLampingSpec.reference_transfer (fun c => same_readers c) h⟩,
    fun ⟨o,h⟩ => ⟨o,ConfirmedLampingSpec.reference_transfer (fun c => (same_readers c).symm) h⟩⟩

theorem implementation (o : Oracle) (obs : ReferenceObservation) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (ReachableSourceReference.Represents (reader (confirmed graphRaw)) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (confirmed graphRaw))) o B I phys F obs) ↔
    (ReachableSourceReference.Represents (reader meaning) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader meaning)) o B I phys F obs) :=
  ⟨LampingCheckpointWires.transfer_closed (fun c => same_readers c),
   LampingCheckpointWires.transfer_closed (fun c => (same_readers c).symm)⟩

theorem unchanged (off : GateOperandFront.decode g k = none) :
    meaning t g k ps w ↔ SparseReferenceSchedules.meaning t g k ps w :=
  ConfirmedLampingSpec.confirmed_congr (fun _ _ => or_iff_left (GateOperandSource.no_decode off))

theorem old (off : GateOperandFront.possible k = false) :
    Selects meaning t g k b ↔ Selects SparseReferenceSchedules.meaning t g k b := by
  simp only [Selects,unchanged (GateOperandFront.silent off g)]

/-- The physical front contributes this answer solely because one legal
    source history has all four actual lexical edges, also in the presence
    of any reports from the older port geometries. -/
theorem gate (A : Placement) (marks : BodyPlacementAudit.expected A = true) :
    Selects meaning src (compileRoot A src) producer d ↔ d = false := by
  have id_ := GateOperandFront.at_producer A marks
  have bit : Selects meaning src (compileRoot A src) producer false :=
    ReportUnionTrace.comm_iff.mpr (.inr (GateOperandSource.comm_of_decode id_))
  exact ⟨fun h => PositiveReportSupport.consistent raw h bit,fun eq => eq ▸ bit⟩

theorem at_prefix (A : Placement) (marks : BodyPlacementAudit.expected A = true)
    (path : Trace (Fires R src) fs (refInit A src) r) (id_ : key r p n = some producer) :
    Justifies (reader meaning) src r p n d ↔ d = false := by
  rw [SharedInputGraphSpec.named _ id_,DynamicCopyExtension.initial_on_trace path]
  exact gate A marks

theorem exposed (A : Placement) (marks : BodyPlacementAudit.expected A = true) :
    ∃ fs p n, fs.length ≤ 5 ∧ Trace (Fires (reader meaning) src) fs (refInit A src) (BodyPlacementAudit.finalState A) ∧
      HistoryOracle.LiveFan (BodyPlacementAudit.finalState A) p n ∧
      key (BodyPlacementAudit.finalState A) p n = some producer ∧
      ∀ d, Justifies (reader meaning) src (BodyPlacementAudit.finalState A) p n d ↔ d = false := by
  obtain ⟨fs,len,path⟩ := BodyPlacementAudit.legal (reader meaning) A
  obtain ⟨p,n,live,here⟩ := (BodyPlacementAudit.found_iff _).mp ((BodyPlacementAudit.classification A).1.trans marks)
  exact ⟨fs,p,n,len,path,live,here,fun _ => at_prefix A marks path here⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem frozen_choices : FrozenSevenContacts.Choices meaning := by
  intro s b
  let tk := FrozenSevenContacts.name s
  have before := (SparseReferenceSchedules.frozen_choices s _).mpr rfl
  have bit : Selects meaning src GroupedConservativeAudit.g tk (FrozenSevenContacts.answer s) := by
    apply (ReportUnionTrace.old_choice before).mpr
    intro _
    have chk : (GateOperandFront.decode GroupedConservativeAudit.g tk).all (fun k =>
        SparseForkSeparation.separated src k false true && SparseForkSeparation.separated src k true false) = true := by
      cases s with
      | first => decide +kernel
      | window z => cases z <;> decide +kernel
      | missing i => cases i <;> decide +kernel
    cases eq : GateOperandFront.decode GroupedConservativeAudit.g tk with
    | none => exact fun ⟨_,_,rd,_⟩ => GateOperandSource.no_decode eq rd
    | some tickets =>
      simp only [eq,Option.all_some,Bool.and_eq_true] at chk
      apply OperandForkSeparation.no_cross eq
      intro i j ne
      cases i <;> cases j <;> first | contradiction | exact chk.1 | exact chk.2
  exact ⟨fun h => PositiveReportSupport.consistent raw h bit,fun eq => eq ▸ bit⟩

theorem eager_choices : EagerBodyCriterion.Choices meaning := by
  exact ⟨fun _ => (old (by decide +kernel)).trans (SparseReferenceSchedules.eager_choices.1 _),
    fun _ => (old (by decide +kernel)).trans (SparseReferenceSchedules.eager_choices.2 _)⟩

theorem mixed_choices : GroupedResidualCertificate.Choices meaning := by
  exact ⟨fun _ => (old (by decide +kernel)).trans (SparseReferenceSchedules.mixed_choices.1 _),
    fun i _ => (old (by cases i <;> decide +kernel)).trans (SparseReferenceSchedules.mixed_choices.2 i _)⟩

theorem open_choice : Selects meaning Source.openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey d ↔ d = false :=
  (old (by decide +kernel)).trans SparseCallBindings.open_choice

theorem repeated_choice (c : Bool) :
    Selects meaning RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) d ↔ d = true :=
  (old (by cases c <;> decide +kernel)).trans (SparseCallBindings.repeated_choice c)

/-- The additional observation handles a gate front. The next gate child
    has a different pair of native producer ports. -/
theorem child_missing (ps w) : ¬ raw src BodyPlacementGap.g child ps w := by
  rintro ((old_ | sparse) | operand)
  · exact GateOperandSchedules.child_no_raw _ _ old_
  · exact SparseBindingEvidence.no_decode (g := BodyPlacementGap.g) (k := child) (by decide +kernel) sparse
  · exact GateOperandSource.no_decode (GateOperandFront.silent (k := child) (by decide +kernel) _) operand

theorem not_input_sound : ¬ EagerBodyCriterion.InputSound meaning place src ResidualRequestReadback.observation := by
  intro yes
  obtain ⟨_,_,report,_⟩ := ((GateOperandSchedules.necessary yes).2.2 true).mpr rfl
  exact child_missing _ _ report.1

end S8S10.PortOrigin.OperandReference
