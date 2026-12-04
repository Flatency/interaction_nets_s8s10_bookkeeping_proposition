import S8S10.CopiedGateAccess
import S8S10.GateFamilyGap

namespace S8S10.PortOrigin.CopiedGateReference

open GroupedSelfLive (src nf closed)
open SourceReportSchedules (reader Selects)
open PositiveReportSupport (confirmed)
open DescendantWindowSpec (add)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace MaximalRun Unlabelled)
open BodyPlacementGap (producer place)
open GateOperandSchedules (inner child)
open GateOperandPlacements (copiedGate copiedInner argumentBody cost entries)
open ResidualRequestReadback (observation)
open TerminalReportTables (Decisions)

/-- Reports are combined before confirmation. The extra reader has no
    priority and is consulted on every input and key. -/
abbrev extra := CopiedGateSource.reports CopiedGateFront.decode
abbrev raw := add GateReference.raw extra
abbrev meaning := confirmed raw
abbrev graphRaw := add GateReference.graphRaw (CopiedGateAccess.graphReports CopiedGateFront.decode)

theorem raw_eq (ct : t.Closed) : graphRaw t g k ps w ↔ raw t g k ps w :=
  or_congr (GateReference.raw_eq ct) (CopiedGateAccess.report_iff ct)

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

theorem unchanged (off : CopiedGateFront.decode g k = none) : meaning t g k ps w ↔ GateReference.meaning t g k ps w :=
  ConfirmedLampingSpec.confirmed_congr (fun _ _ => or_iff_left (CopiedGateSource.no_decode off))

theorem old (off : CopiedGateFront.shape k = none) : Selects meaning t g k d ↔ Selects GateReference.meaning t g k d := by
  simp only [Selects,unchanged (CopiedGateFront.silent off g)]

theorem gate (marks : BodyPlacementAudit.expected A = true) :
    Selects meaning src (compileRoot A src) producer d ↔ d = false :=
  (old (by decide +kernel)).trans (GateReference.gate marks)

theorem inner_choice (marks : BodyPlacementAudit.expected A = true) :
    Selects meaning src (compileRoot A src) inner d ↔ d = true :=
  (old (by decide +kernel)).trans (GateReference.inner_choice marks)

theorem child_at (marks : BodyPlacementAudit.expected A = true) :
    Selects meaning src (compileRoot A src) child d ↔ d = true :=
  (old (by decide +kernel)).trans (GateReference.child_at marks)

theorem copied_inner (marks : BodyPlacementAudit.expected A = true) (body : A argumentBody = false) (b : Bool) :
    Selects meaning src (compileRoot A src) (copiedInner b) d ↔ d = true :=
  (old (by cases b <;> decide +kernel)).trans (GateFamilyGap.copied_ann marks body b)

theorem copied_gate (marks : BodyPlacementAudit.expected A = true) (body : A argumentBody = false) (b : Bool) :
    Selects meaning src (compileRoot A src) (copiedGate b) d ↔ d = true := by
  have id_ : CopiedGateFront.decode (compileRoot A src) (copiedGate b) = some (CopiedGateSource.examplePorts b) :=
    CopiedGateFront.at_key marks body b
  have yes : Selects meaning src (compileRoot A src) (copiedGate b) true := ReportUnionTrace.ann_iff.mpr
    (.inr ⟨CopiedGateSource.confirmed_ann id_,fun ⟨ps,w,rd,_⟩ => GateFamilyLimits.copied_missing A b ps w rd⟩)
  exact ⟨fun h => PositiveReportSupport.consistent raw h yes,fun eq => eq ▸ yes⟩

/-- At every listed site the selected bit has positive, jointly exposed
    source evidence. Uniqueness also excludes counterevidence on other scripts. -/
theorem choices (marks : BodyPlacementAudit.expected A = true) :
    ∀ k d, (k,d) ∈ entries (A argumentBody) → ∀ b, Selects meaning src (compileRoot A src) k b ↔ b = d := by
  intro k d mem b
  cases mode : A argumentBody with
  | true =>
    simp only [entries,mode,if_true,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e | e | e <;> cases e
    · exact inner_choice marks
    · exact gate marks
    · exact child_at marks
  | false =>
    simp only [entries,mode,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e | e | e | e | e | e <;> cases e
    · exact inner_choice marks
    · exact copied_inner marks mode true
    · exact copied_inner marks mode false
    · exact gate marks
    · exact copied_gate marks mode true
    · exact copied_gate marks mode false

/-- The driver supplies one native terminating run. The producer selections
    above construct a report-reader certificate on this same labelled run. -/
theorem certificate (marks : BodyPlacementAudit.expected A = true) :
    ∃ z, GateOperandPlacements.finish A = some z ∧ Decisions meaning A src z.past.reverse z ∧
      z.past.length = cost A ∧ Readback.graphRoot? (graphOf z.net) = some nf := by
  obtain ⟨z,found,path,halt,len,list,root⟩ := GateOperandPlacements.witness marks
  refine ⟨z,found,⟨⟨_,path⟩,halt,?_⟩,len,root⟩
  intro c mem
  have seen := List.mem_map_of_mem (f := GroupedResidualCertificate.entry) mem
  rw [list] at seen
  obtain ⟨⟨k,b⟩,keep,h⟩ := List.mem_map.mp seen
  exact ⟨k,(congrArg Prod.fst h).symm,fun d => (choices marks k b keep d).trans (congrArg (d = ·) (congrArg Prod.snd h) |> Eq.to_iff)⟩

/-- Every maximal interleaving on all sixteen placements now has a finite
    endpoint, the indicated interaction count, and precisely the source NF. -/
theorem family_maximal (marks : BodyPlacementAudit.expected A = true)
    (path : MaximalRun (Unlabelled (Fires (reader meaning) src)) (refInit A src) out) :
    ∃ u, out = some (cost A,u) ∧ Readback.graphRoot? (graphOf u.net) = some nf ∧
      ∀ v, observation.denotes u v ↔ v = nf :=
  GateOperandPlacements.report_maximal marks (choices marks) path

theorem input_sound (marks : BodyPlacementAudit.expected A = true) : EagerBodyCriterion.InputSound meaning A src observation := by
  obtain ⟨z,_,cert,_,_⟩ := certificate marks
  refine ⟨?_,?_⟩
  · intro fs r p n path live
    have pre := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees closed)).mp path.steps
    obtain ⟨c,mem,k,orig,now⟩ := cert.enabled closed pre live
    obtain ⟨_,id_,ok⟩ := cert.choices c mem
    cases Option.some.inj (orig.symm.trans id_)
    exact ⟨c.answer,(SharedInputGraphSpec.named _ now).mpr ((RefState.initialNet_of_steps pre).symm ▸ (ok c.answer).mpr rfl)⟩
  · intro fs z path end_
    have halt : Schedule.Terminal (Unlabelled (Fires (reader meaning) src)) z := by
      rintro v ⟨f,⟨b,e⟩,_⟩
      exact (ref_terminal_iff (fun _ _ _ => b) _).mpr end_ v ⟨f,e⟩
    obtain ⟨out,fin,_,read⟩ := family_maximal marks (.finite path.steps halt)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj fin)
    exact ⟨nf,(read _).mpr rfl,(LampingProjection.lampingResult_iff closed).mpr GroupedSelfLive.normalized⟩

def masks := (AffinePlacements.markings src).filter fun m => BodyPlacementAudit.expected (AffinePlacements.place m)
def costCount (n : Nat) := masks.countP fun m => cost (AffinePlacements.place m) == n

theorem distribution : masks.length = 16 ∧ [31,32,33,34,52,53,54,55].map costCount = [1,3,3,1,1,3,3,1] := by
  decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem frozen_choices : FrozenSevenContacts.Choices meaning := by
  intro s b
  apply (old ?_).trans (GateReference.frozen_choices s b)
  cases s with
  | first => decide +kernel
  | window z => cases z <;> decide +kernel
  | missing i => cases i <;> decide +kernel

theorem eager_choices : EagerBodyCriterion.Choices meaning :=
  ⟨fun _ => (old (by decide +kernel)).trans (GateReference.eager_choices.1 _),
   fun _ => (old (by decide +kernel)).trans (GateReference.eager_choices.2 _)⟩

theorem mixed_choices : GroupedResidualCertificate.Choices meaning :=
  ⟨fun _ => (old (by decide +kernel)).trans (GateReference.mixed_choices.1 _),
   fun i _ => (old (by cases i <;> decide +kernel)).trans (GateReference.mixed_choices.2 i _)⟩

theorem eager (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedEagerResidualGap.seed out) :
    ∃ z, out = some (24,z) ∧ ∀ v, observation.denotes z v ↔ v = nf := EagerBodyCriterion.maximal eager_choices run

theorem mixed (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedSelfConsequences.seed out) :
    ∃ z, out = some (37,z) ∧ Readback.graphRoot? (graphOf z.net) = some nf ∧ ∀ v, observation.denotes z v ↔ v = nf :=
  GroupedResidualCertificate.maximal mixed_choices run

theorem frozen (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedConservativeAudit.seed out) :
    ∃ z, out = some (61,z) ∧ graphOf z.net = graphOf (GroupedConservativeAudit.atStep 61).net ∧
      Readback.graphRoot? (graphOf z.net) = some nf ∧ ∀ v, observation.denotes z v ↔ LampingProjection.LampingResult src v :=
  FrozenSevenContacts.maximal frozen_choices run

theorem open_choice : Selects meaning Source.openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey d ↔ d = false :=
  (old (by decide +kernel)).trans GateReference.open_choice

theorem repeated_choice (c : Bool) :
    Selects meaning RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) d ↔ d = true :=
  (old (by cases c <;> decide +kernel)).trans (GateReference.repeated_choice c)

/-- The previous wire-level results at these contacts are retained in both
    directions, including a report whose four cells select no patch. -/
theorem open_rows : meaning Source.openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey ps w ↔
    SparseCallBindings.meaning Source.openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey ps w :=
  (unchanged (by decide +kernel)).trans ((GateReference.unchanged (by decide +kernel)).trans (OperandReference.unchanged (by decide +kernel)))

theorem repeated_rows (c : Bool) : meaning RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) ps w ↔
    SparseCallBindings.meaning RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) ps w :=
  (unchanged (by cases c <;> decide +kernel)).trans ((GateReference.unchanged (by cases c <;> decide +kernel)).trans
    (OperandReference.unchanged (by cases c <;> decide +kernel)))

theorem open_first (pre : Schedule.Steps (RefStep o) k PortOrigin.Trace.openStart r) (first : PortOrigin.Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Justifies (reader meaning) Source.openSource r p n d ↔ d = false := by
  obtain ⟨_,base,_,⟨_,id,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have key : ProducerBindingTransport.key r p n = some BinaryCopyExamples.openKey := id.trans (canonical.symm.trans (Option.some_get _).symm)
  rw [SharedInputGraphSpec.named _ key,base]
  exact open_choice

theorem repeated_site (c : Bool) (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : RepeatedAllScheduleContacts.classify r p n = some (if c then 4 else 5)) :
    Justifies (reader meaning) RepeatedSource.source r p n d ↔ d = true := by
  have key : ProducerBindingTransport.key r p n = some (BinaryCopyExamples.repKey c) :=
    (RepeatedAllScheduleContacts.classify_iff (i := if c then 4 else 5)).mp named
  rw [SharedInputGraphSpec.named _ key,RefState.initialNet_of_steps pre]
  exact repeated_choice c

end S8S10.PortOrigin.CopiedGateReference
