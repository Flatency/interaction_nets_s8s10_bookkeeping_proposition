import S8S10.RepeatedFinalPublicAnn
import S8S10.NativeFanPublicTrace

namespace S8S10.PortOrigin.SeparatedBodyFanGate
open SourceTableSemantics (Fires)
open NativeRetainedFanNames (record key)
open LampingReadbackConstruction (fork)

abbrev reader := CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning)

/-- On an actual public fan edge, the original raw-union exclusion forces
ANN. Neither the frame's bit nor equal runtime keys is assumed. -/
theorem ann_action (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (clear : ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw t r.initialNet k) :
    f.action = actionOf .dupPos .dupNeg true := by
  have shape : ∃ bit, f.action = actionOf .dupPos .dupNeg bit := by
    obtain ⟨bit,fire⟩ := edge.1
    cases fire with
    | @fire p n a b rhs active rule =>
      change a = .dupPos at positive
      change b = .dupNeg at negative
      subst a; subst b
      exact ⟨bit,rfl⟩
  obtain ⟨bit,act⟩ := shape
  cases bit with
  | true => exact act
  | false =>
    obtain ⟨ps,rows,⟨full,found,old,oldfound,reported⟩,selected⟩ :=
      edge.2 false (by rw [act]; rfl)
    have same : k = old := Option.some.inj
      (named.symm.trans ((CompleteMeetingKeys.old_key_eq found).trans oldfound))
    subst old
    have occupied := (((BindingChoice.select_eq_some_iff ..).mp selected).2 false).mpr rfl false true
    exact (clear ⟨ps,rows,reported.1,false,true,by decide,occupied.mp (Patch.supports_comm false true)⟩).elim

/-- Equal optional keys are derived from two actual retained producer
records: slots 2 and 3 of one lambda-copy, with the same complete parents.
No equality of folded keys is promoted to equality of full producer trees. -/
theorem gate (edge : Fires reader t r f u)
    (positive : f.action.positive = .dupPos) (negative : f.action.negative = .dupNeg)
    (named : ProducerBindingTransport.key r f.positiveId f.negativeId = some k)
    (clear : ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw t r.initialNet k)
    (left : record r f.positiveId .dupPos =
      some (.output (actionOf .lam .dupNeg false) 2 lam request))
    (right : record r f.negativeId .dupNeg =
      some (.output (actionOf .lam .dupNeg false) 3 lam request)) :
    NativeFanPublicTrace.Gate r f := by
  refine Or.inl ⟨ann_action edge positive negative named clear,?_⟩
  simp [key,left,right,fork,actionOf]

namespace Repeated
open RepeatedSource (source)
open RepeatedFinalAnnShapes (state positiveId negativeId)
open RepeatedFinalPublicAnn (frame after complete public_ann)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def parents (b : Bool) := match (complete b).1 with
  | .output _ _ l r => (l,r)
  | .input n => (.input n,.input n)

theorem retained_twins (b : Bool) :
    record (state b) (positiveId b) .dupPos =
      some (.output (actionOf .lam .dupNeg false) 2 (parents b).1 (parents b).2) ∧
    record (state b) (negativeId b) .dupNeg =
      some (.output (actionOf .lam .dupNeg false) 3 (parents b).1 (parents b).2) := by
  cases b <;> exact ⟨rfl,rfl⟩

/-- Both remaining original D0 fan edges satisfy the existing generic Gate,
with report choice and retained-key geometry proved independently. -/
theorem gate (b : Bool) : NativeFanPublicTrace.Gate (state b) (frame b) :=
  SeparatedBodyFanGate.gate (public_ann b) rfl rfl
    (RepeatedFinalAnnShapes.named b)
    (by rw [RepeatedFinalAnnShapes.actual_initial]; exact RepeatedFinalPublicAnn.no_raw_cross b)
    (retained_twins b).1 (retained_twins b).2

theorem checked (b : Bool) : NativeFanPublicTrace.CheckedFire reader source (state b) (frame b) (after b) :=
  ⟨public_ann b,gate b⟩
end Repeated
end S8S10.PortOrigin.SeparatedBodyFanGate
