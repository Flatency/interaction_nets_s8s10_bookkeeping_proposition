import S8S10.NativeKeyedPositiveFanControl

namespace S8S10.PortOrigin.NativeKeyedShapeControls

open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open AffineAdminPatch (administrative shapePreserving)
open DemandSkeletonCuts (residual)

private theorem no_new_fan (shape : shapePreserving a b = true)
    (left : a ≠ .dupPos) (right : b ≠ .dupNeg)
    (rule : nativeRhs bit a b = some rhs) :
    rhs.nodes.all (fun row => row.2 != .dupPos && row.2 != .dupNeg) = true := by
  cases a <;> cases b <;> simp only [shapePreserving,administrative] at shape
  all_goals first | contradiction | exact (left rfl).elim | exact (right rfl).elim | skip
  all_goals cases bit <;> cases rule <;> decide +kernel

/-- In particular this handles all three eraser/unary pairs. Neither
endpoint is replaced by a fan and every live fan retains its actual ID
and producer key. This reuses the original shape-preserving simulations. -/
theorem root_equiv_without_fan (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (shape : shapePreserving f.action.positive f.action.negative = true)
    (noFan : f.action.positive ≠ .dupPos ∧ f.action.negative ≠ .dupNeg) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) := by
  apply NativeKeyedFanControl.shape_root_equiv wf step shape
  have eq := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire i j a b rhs live rule =>
    intro n tag resident fan
    rcases FanExchangeGraph.contract_member.mp resident with ⟨old,ni,nj⟩ | ⟨slot,mem,rfl⟩
    · have name : DemandSkeletonCuts.names [frameOf o r i j a b] n = n := by
        simp [DemandSkeletonCuts.names,residual,frameOf,r.net.lt_nextId_of_mem old]
      rw [name]
      exact (eq n tag old ni nj).symm
    · have impossible := List.all_eq_true.mp (no_new_fan shape noFan.1 noFan.2 rule) _ mem
      rcases fan with rfl|rfl <;> simp at impossible

/-- All 14 entries of shapePreserving now have the same actual compiled
prefix interface: eight administrative, three fan/unary and three
eraser/unary. This does not cover arbitrary erasure or copying. -/
theorem root_equiv (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (step : RefFire o r f s)
    (shape : shapePreserving f.action.positive f.action.negative = true) :
    (∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (labelKey s) fuel [] ctx (.pin 0) = some t) := by
  have wf := reference_compiled_wellFormed closed pre
  by_cases admin : administrative f.action.positive f.action.negative = true
  · exact NativeKeyedAdmin.fire_root_equiv wf step admin
  · by_cases fan : f.action.positive = .dupPos ∨ f.action.negative = .dupNeg
    · exact NativeKeyedPositiveFanControl.compiled_remaining closed pre step shape (Bool.eq_false_iff.mpr admin) fan
    · exact root_equiv_without_fan wf step shape ⟨fun h => fan (.inl h),fun h => fan (.inr h)⟩

end S8S10.PortOrigin.NativeKeyedShapeControls
