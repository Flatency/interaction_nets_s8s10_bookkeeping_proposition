import S8S10.OperandReference
import S8S10.GateChildAccess
import S8S10.GateInnerReference
import S8S10.GateOperandPlacements
import S8S10.GateFamilyLimits

namespace S8S10.PortOrigin.GateReference

open GroupedSelfLive (src nf closed)
open SourceReportSchedules (reader Selects)
open PositiveReportSupport (confirmed)
open DescendantWindowSpec (add)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace MaximalRun Unlabelled)
open BodyPlacementGap (producer place)
open GateOperandSchedules (inner child)
open GateOperandPlacements (argumentBody cost)
open ProducerBindingTransport (key)

abbrev raw := add OperandReference.raw GateChildOrigin.reports
abbrev meaning := confirmed raw
abbrev graphRaw := add OperandReference.graphRaw GateChildAccess.graphReports

theorem raw_eq (ct : t.Closed) : graphRaw t g k ps w ↔ raw t g k ps w :=
  or_congr (OperandReference.raw_eq ct) (GateChildAccess.report_iff ct)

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

theorem unchanged (off : GateChildOrigin.decode g k = none) :
    meaning t g k ps w ↔ OperandReference.meaning t g k ps w :=
  ConfirmedLampingSpec.confirmed_congr (fun _ _ => or_iff_left (GateChildOrigin.no_decode off))

theorem old (off : GateChildOrigin.decode g k = none) :
    Selects meaning t g k b ↔ Selects OperandReference.meaning t g k b := by
  simp only [Selects,unchanged off]

theorem silent (k : ProducerBindingTransport.Key) (off : GateChildOrigin.split k = none) (g : Net Tag) :
    GateChildOrigin.decode g k = none := by simp [GateChildOrigin.decode,off]

theorem gate (marks : BodyPlacementAudit.expected A = true) :
    Selects meaning src (compileRoot A src) producer d ↔ d = false :=
  (old (silent producer (by decide +kernel) _)).trans (OperandReference.gate A marks)

theorem inner_choice (marks : BodyPlacementAudit.expected A = true) :
    Selects meaning src (compileRoot A src) inner d ↔ d = true :=
  (old (silent inner (by decide +kernel) _)).trans ((OperandReference.old (by decide +kernel)).trans (GateInnerReference.inner_at marks d))

theorem child_choice (marks : BodyPlacementAudit.expected A = true)
    (clear : ∀ ps w, ¬ OperandReference.raw src (compileRoot A src) child ps w) :
    Selects meaning src (compileRoot A src) child d ↔ d = true := by
  have yes : Selects meaning src (compileRoot A src) child true := ReportUnionTrace.ann_iff.mpr
    (.inr ⟨GateChildOrigin.confirmed_ann (GateChildOrigin.at_child A marks),fun ⟨ps,w,z,_⟩ => clear ps w z⟩)
  exact ⟨fun h => PositiveReportSupport.consistent raw h yes,fun h => h ▸ yes⟩

private theorem marked_place : BodyPlacementAudit.expected place = true := by decide +kernel

theorem choices : GateOperandSchedules.Choices meaning :=
  ⟨fun _ => gate marked_place,fun _ => inner_choice marked_place,fun _ => child_choice marked_place OperandReference.child_missing⟩

/-- Here the source-derived choices satisfy both directions of the native
    criterion for coverage and terminal soundness at the fixed marking. -/
theorem input_sound : EagerBodyCriterion.InputSound meaning place src ResidualRequestReadback.observation :=
  GateOperandSchedules.input_iff.mpr choices

theorem maximal (path : MaximalRun (Unlabelled (Fires (reader meaning) src)) BodyPlacementGap.seed out) :
    ∃ z, out = some (31,z) ∧ graphOf z.net = graphOf GateOperandSchedules.good.net ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = nf :=
  GateOperandSchedules.maximal choices path

/-- Cross-schedule recognition uses just the producer and output, on any
    native reference prefix. The source reader never looks up physical IDs. -/
theorem gate_prefix (marks : BodyPlacementAudit.expected A = true)
    (path : Trace (Fires R src) fs (refInit A src) r) (named : key r p n = some producer) :
    Justifies (reader meaning) src r p n d ↔ d = false := by
  rw [SharedInputGraphSpec.named _ named,DynamicCopyExtension.initial_on_trace path]
  exact gate marks

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem frozen_choices : FrozenSevenContacts.Choices meaning := by
  intro s b
  apply Iff.trans (old (silent (FrozenSevenContacts.name s) ?_ _)) (OperandReference.frozen_choices s b)
  cases s with
  | first => decide +kernel
  | window z => cases z <;> decide +kernel
  | missing i => cases i <;> decide +kernel

theorem eager_choices : EagerBodyCriterion.Choices meaning :=
  ⟨fun _ => (old (by decide +kernel)).trans (OperandReference.eager_choices.1 _),
    fun _ => (old (by decide +kernel)).trans (OperandReference.eager_choices.2 _)⟩

theorem mixed_choices : GroupedResidualCertificate.Choices meaning :=
  ⟨fun _ => (old (by decide +kernel)).trans (OperandReference.mixed_choices.1 _),
    fun i _ => (old (by cases i <;> decide +kernel)).trans (OperandReference.mixed_choices.2 i _)⟩

theorem open_choice : Selects meaning Source.openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey d ↔ d = false :=
  (old (by decide +kernel)).trans OperandReference.open_choice

theorem repeated_choice (c : Bool) :
    Selects meaning RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) d ↔ d = true :=
  (old (by cases c <;> decide +kernel)).trans (OperandReference.repeated_choice c)

theorem child_at (marks : BodyPlacementAudit.expected A = true) :
    Selects meaning src (compileRoot A src) child b ↔ b = true :=
  child_choice marks (GateFamilyLimits.child_missing A)

theorem child_prefix (marks : BodyPlacementAudit.expected A = true)
    (path : Trace (Fires R src) fs (refInit A src) r) (named : key r p n = some child) :
    Justifies (reader meaning) src r p n d ↔ d = true := by
  rw [SharedInputGraphSpec.named _ named,DynamicCopyExtension.initial_on_trace path]
  exact child_at marks

/-- All three decisions are derived from source evidence. No schedule or
    family of oracle answers is supplied by the caller. -/
theorem family_maximal (marks : BodyPlacementAudit.expected A = true) (eager : A argumentBody = true)
    (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) (refInit A src) out) :
    ∃ u, out = some (cost A,u) ∧ Readback.graphRoot? (graphOf u.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes u v ↔ v = nf := by
  apply GateOperandPlacements.report_maximal marks _ run
  intro k d entry b
  simp only [GateOperandPlacements.entries,eager,if_true,List.mem_cons,List.not_mem_nil,or_false] at entry
  rcases entry with eq | eq | eq <;> cases eq
  · exact inner_choice marks
  · exact gate marks
  · exact child_at marks

theorem count : ((AffinePlacements.markings src).filter fun m =>
    let A := AffinePlacements.place m
    BodyPlacementAudit.expected A && A argumentBody).length = 8 := by decide +kernel

end S8S10.PortOrigin.GateReference
