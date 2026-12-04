import S8S10.OperandReference
import S8S10.GateOperandPlacements
import S8S10.GateChildOrigin

namespace S8S10.PortOrigin.GateFamilyLimits

open GroupedSelfLive (src closed)
open GateOperandSchedules (child)
open GateOperandPlacements (copiedGate copiedInner argumentBody)
open ProducerBindingTransport (Key)
open SourceReportSchedules (Selects)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def absent (g : Net Tag) (k : Key) := ReturnCoverageAudit.missing src g k &&
  (DynamicCopySockets.pin g k.1 false).isNone && (LampingBinderCut.window g k).isNone &&
  (GroupedResidualPins.decode g k).isNone && (EagerBodyPins.decode g k).isNone

private theorem no_operand (h : absent g k = true) (off : GateOperandFront.possible k = false) :
    ¬ OperandReference.raw src g k ps w := by
  simp only [absent,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨old,pin⟩,window_⟩,res⟩,eager⟩ := h
  have group : GroupedLambdaSockets.fromKey g k = none := by
    simp only [ReturnCoverageAudit.missing,Bool.and_eq_true,Option.isNone_iff_eq_none] at old
    exact old.1.2
  rintro ((((((early|copy)|local_)|residual)|body)|sparse)|operand)
  · exact ReturnCoverageAudit.missing_no_report closed old early
  · exact CopiedReturnCalls.silent (j := false) (Or.inl pin) copy
  · obtain ⟨_,_,_,_,hit,_⟩ := local_; simp [window_] at hit
  · obtain ⟨_,_,hit,_⟩ := residual; simp [res] at hit
  · obtain ⟨_,_,_,_,_,hit,_⟩ := body; simp [eager] at hit
  · exact SparseBindingEvidence.no_decode group sparse
  · exact GateOperandSource.no_decode (GateOperandFront.silent off g) operand

private def test (g : Net Tag) := absent g child && absent g (copiedGate false) && absent g (copiedGate true)

set_option maxHeartbeats 0 in
private theorem all_masks : (AffinePlacements.markings src).all (fun m => test (compileRoot (AffinePlacements.place m) src)) = true :=
  by decide +kernel

private theorem all_ (A : Placement) : test (compileRoot A src) = true := by
  obtain ⟨m,mem,base⟩ := AffinePlacements.covers src A
  exact base ▸ List.all_eq_true.mp all_masks m mem

attribute [local irreducible] absent

/-- No script of the operand extension supplies even an undecided report
    at the child, on any marking of this source. -/

theorem child_missing (A : Placement) (ps w) : ¬ OperandReference.raw src (compileRoot A src) child ps w := by
  have h := all_ A
  simp only [test,Bool.and_eq_true] at h
  exact no_operand h.1.1 (by decide +kernel)

theorem copied_missing (A : Placement) (side : Bool) (ps w) :
    ¬ (DescendantWindowSpec.add OperandReference.raw GateChildOrigin.reports) src (compileRoot A src) (copiedGate side) ps w := by
  have h := all_ A
  simp only [test,Bool.and_eq_true] at h
  have miss : absent (compileRoot A src) (copiedGate side) = true := by
    cases side with
    | false => exact h.1.2
    | true => exact h.2
  rintro (old | fresh)
  · exact no_operand miss (by cases side <;> decide +kernel) old
  · have split : GateChildOrigin.split (copiedGate side) = none := by cases side <;> decide +kernel
    exact GateChildOrigin.no_decode (by simp [GateChildOrigin.decode,split]) fresh

end S8S10.PortOrigin.GateFamilyLimits


