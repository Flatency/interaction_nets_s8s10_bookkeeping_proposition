import S8S10.SourceReportSchedulesCore
import S8S10.BindingReportSupport

namespace S8S10.PortOrigin.PositiveReportSupport

open SourceReportSchedules (Reports Selects Consistent)
open BindingChoice (binding)
open ProducerBindingTransport (Key)

/-- Candidate mathematical reader. Keep an actual report only if every
    occupied cell of every report at this key is occupied here. This includes
    reports with missing cells and reports that select neither patch. -/
def confirmed (D : Reports) : Reports := fun t g k ps w =>
  D t g k ps w ∧ ∀ ys z, D t g k ys z → ∀ i j, binding z i j → binding w i j

def OffDiagonal (D : Reports) (t : Term) (g : Net Tag) (k : Key) : Prop :=
  ∃ ps w, D t g k ps w ∧ ∃ i j, i ≠ j ∧ binding w i j

theorem forget (rd : Selects (confirmed D) t g k b) : Selects D t g k b :=
  BindingReportSupport.forget (R := D t g k) rd

theorem comm_iff : Selects (confirmed D) t g k false ↔ Selects D t g k false :=
  BindingReportSupport.comm_iff (R := D t g k)

theorem ann_iff : Selects (confirmed D) t g k true ↔ Selects D t g k true ∧ ¬ OffDiagonal D t g k :=
  BindingReportSupport.ann_iff (R := D t g k)

theorem comm_off (hit : Selects D t g k false) : OffDiagonal D t g k :=
  BindingReportSupport.comm_off (R := D t g k) hit

theorem consistent (D : Reports) : Consistent (confirmed D) := by
  exact fun {t g k _ _} => BindingReportSupport.unique (R := D t g k)

/-- Source evidence at one key expressed entirely with the original reader. -/
def Evidence (D : Reports) (t : Term) (g : Net Tag) (k : Key) : Bool → Prop
  | false => Selects D t g k false
  | true => Selects D t g k true ∧ ¬ OffDiagonal D t g k

theorem selects_iff : Selects (confirmed D) t g k b ↔ Evidence D t g k b := by
  cases b
  · exact comm_iff
  · exact ann_iff

theorem coverage_at : (∃ b, Selects (confirmed D) t g k b) ↔
    Selects D t g k false ∨ (Selects D t g k true ∧ ¬ OffDiagonal D t g k) :=
  BindingReportSupport.coverage_iff (R := D t g k)

/-- A previously covered key loses coverage exactly when it had ANN,
    had no COMM, and some report supplied an off-diagonal binding. -/
theorem loses_coverage_iff : ((∃ b, Selects D t g k b) ∧ ¬ ∃ b, Selects (confirmed D) t g k b) ↔
    Selects D t g k true ∧ ¬ Selects D t g k false ∧ OffDiagonal D t g k := by
  classical
  rw [coverage_at,Bool.exists_bool]
  constructor
  · rintro ⟨old,absent⟩
    have noComm := fun h => absent (.inl h)
    have ann := old.resolve_left noComm
    exact ⟨ann,noComm,Classical.byContradiction fun h => absent (.inr ⟨ann,h⟩)⟩
  · rintro ⟨ann,noComm,off⟩
    exact ⟨.inr ann,fun h => h.elim noComm (fun hit => hit.2 off)⟩

end S8S10.PortOrigin.PositiveReportSupport
