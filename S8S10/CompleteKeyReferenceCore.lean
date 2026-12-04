import S8S10.CompleteMeetingLegacy
import S8S10.SourceReportSchedulesCore

namespace S8S10.PortOrigin.CompleteKeyReference

open CompleteMeetingKeys (Key key oldKey)
open SourcePlacementRecovery (fromGraph placement)
open SourceTableSemantics (Reader)

/-- A public port report may use full producers, including the demand root
    or an unused binder's eraser. Source and port semantics still have to
    justify decisions separately. -/
abbrev Reports := Term → Net Tag → Key → List Source.Addr → FanJointWitness.Cells → Prop

def reader (D : Reports) : Reader := fun t r p n xs w => ∃ k, key t r p n = some k ∧ D t r.initialNet k xs w

def lift (D : SourceReportSchedules.Reports) : Reports := fun t g k xs w =>
  ∃ previous, oldKey (fromGraph g) t g k = some previous ∧ D t g previous xs w

theorem report_iff (id : key t r p n = some k) :
    reader (lift D) t r p n xs w ↔ SourceReportSchedules.reader D t r p n xs w := by
  simp only [reader,lift,id,Option.some.injEq,exists_eq_left',SourceReportSchedules.reader,CompleteMeetingKeys.old_key_eq id,placement]

end S8S10.PortOrigin.CompleteKeyReference
