import S8S10.GateOperandSchedules
import S8S10.SparseReferenceSchedules

namespace S8S10.PortOrigin.GateInnerReference

open ProducerBindingTransport (Key)
open SourceReportSchedules (Selects)
open GroupedSelfLive (src closed)
open GateOperandSchedules (inner)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- The common cut supplies a diagonal report. Disjoint source uses also
    exclude every off-diagonal wire of the sparse observation. -/
def checked (t : Term) (g : Net Tag) (k : Key) : Bool :=
  ((LampingBinderCut.window g k).any fun w => (w.pins.commonCut t).isSome && GroupedConservativeWindows.diagonal w) &&
  (MultiOwnerBodyReturn.fromKey t g k).isNone && (GroupedResidualPins.decode g k).isNone &&
  (InitialCutDecision.query t g k == some true) &&
  ((GroupedLambdaSockets.fromKey g k).all fun w =>
    SparseForkSeparation.separated t w false true && SparseForkSeparation.separated t w true false)

theorem confirmed (ct : t.Closed) (ok : checked t g k = true) :
    ∀ b, Selects SparseReferenceSchedules.meaning t g k b ↔ b = true := by
  simp only [checked,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨win,ret⟩,extra⟩,query⟩,both⟩ := ok
  obtain ⟨w,atW,yes⟩ := (Option.any_eq_true ..).mp win
  obtain ⟨cut,diag⟩ := Bool.and_eq_true_iff.mp yes
  have before := (GroupedConservativeWindows.choice (d := true) ct atW cut diag ret extra query).mpr rfl
  have base := (BodyReportExtension.preserves ct ⟨_,before⟩).mpr before
  apply SparseReferenceSchedules.old base
  intro _
  cases sockets : GroupedLambdaSockets.fromKey g k with
  | none => exact fun ⟨_,_,rd,_⟩ => SparseBindingEvidence.no_decode sockets rd
  | some s =>
    simp only [sockets,Option.all_some,Bool.and_eq_true] at both
    rw [SparseBindingEvidence.off_iff sockets]
    rintro ⟨i,j,diff,z,seen⟩
    exact SparseForkSeparation.no_wire (by cases i <;> cases j <;> first | contradiction | exact both.1 | exact both.2) z seen

theorem inner_choice : ∀ b, Selects SparseReferenceSchedules.meaning src BodyPlacementGap.g inner b ↔ b = true :=
  confirmed closed (by decide +kernel)

private theorem finite : (AffinePlacements.markings src).all (fun m =>
    let B := AffinePlacements.place m
    !BodyPlacementAudit.expected B || checked src (compileRoot B src) inner) = true := by decide +kernel

/-- The same common-cut observation applies to either placement of the
    self-application and to every choice of the other three free marks. -/
theorem inner_at (marked : BodyPlacementAudit.expected A = true) :
    ∀ b, Selects SparseReferenceSchedules.meaning src (compileRoot A src) inner b ↔ b = true := by
  apply confirmed closed
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,base⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (h : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,h]
  have eq : BodyPlacementAudit.expected (AffinePlacements.place m) = BodyPlacementAudit.expected A := by
    simp only [BodyPlacementAudit.expected,at_ [.arg,.body] (by decide +kernel),at_ BodyPlacementGap.gate (by decide +kernel)]
  have h := List.all_eq_true.mp finite m mem
  change (!BodyPlacementAudit.expected (AffinePlacements.place m) || checked src (compileRoot (AffinePlacements.place m) src) inner) = true at h
  change compileRoot (AffinePlacements.place m) src = _ at base
  simpa only [eq,marked,Bool.not_true,Bool.false_or,base] using h

end S8S10.PortOrigin.GateInnerReference

