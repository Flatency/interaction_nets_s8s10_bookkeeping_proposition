import S8S10.PositiveReportSupport
import S8S10.LocalCutHistory
import S8S10.ResidualCutStandard

namespace S8S10.PortOrigin.ConfirmedLampingSpec

open DescendantWindowSpec (add)
open SourceReportSchedules (Reports reader)
open PositiveReportSupport (confirmed Requirements)
open ReachableSourceReference (Represents closedInputs)
open SourceTableReference (paired)

/-- Replace the graph lookups for the binder sockets, the original input
    window, the grouped lambda bodies, and the return arms by their source
    interpretations. Keep the very same copied-producer and local histories. -/
abbrev sourceReports : Reports :=
  add (add (add (add (add BinderSocketBirth.source InputGraphSocketBindings.source)
    BinderSubtreeReference.sourceRows) BinderReturnReference.sourceReturns)
    CopiedProducerReports.reports) LocalCutHistory.reports

theorem raw_rows (ct : t.Closed) : LocalCutHistory.combined t g k xs w ↔ sourceReports t g k xs w := by
  simp only [LocalCutHistory.combined,ResidualCutReference.base,CopiedReturnReference.reports,
    CopiedReturnReference.extend,CopiedReturnReference.base,BinderReturnReference.reports,
    BinderSubtreeReference.reports,BinderSubtreeReference.base,sourceReports,add,
    BinderSocketBirth.combined_iff ct,InputGraphSocketBindings.reports_iff ct,
    GroupedSocketLamping.reports_iff ct,BinderSubtreeReference.graphRows,BinderSubtreeReference.sourceRows,
    BinderReturnReference.return_iff ct]

/-- Agreement on every literal table at this key transfers negative as
    well as positive evidence. Equality only on selected bits is insufficient. -/
theorem confirmed_congr {D E : Reports}
    (atKey : ∀ ys z, D t g k ys z ↔ E t g k ys z) :
    confirmed D t g k xs w ↔ confirmed E t g k xs w := by
  constructor
  · exact fun ⟨rd,h⟩ => ⟨(atKey ..).mp rd,fun ys z e => h ys z ((atKey ..).mpr e)⟩
  · exact fun ⟨rd,h⟩ => ⟨(atKey ..).mpr rd,fun ys z e => h ys z ((atKey ..).mp e)⟩

theorem rows (ct : t.Closed) : confirmed LocalCutHistory.combined t g k xs w ↔
    confirmed sourceReports t g k xs w := confirmed_congr fun _ _ => raw_rows ct

private theorem readers {t : Term} (ct : t.Closed) :
    reader (confirmed LocalCutHistory.combined) t = reader (confirmed sourceReports) t := by
  funext r p n ps w
  simp only [reader,rows ct]

/-- The public criterion for a reference only. No implementation and no
    cost constant occurs in its statement. This is an equivalence of
    obligations, not an existence proof. -/
theorem reference_iff (D : Reports) (obs : ReferenceObservation) :
    (∃ o, Represents (reader (confirmed D)) closedInputs o ∧
      ReferenceAdequate (paired (reader (confirmed D))) o obs) ↔ Requirements D obs :=
  (ResidualCutStandard.exact_reference_iff _ _).trans
    (NeededResultSpec.reference_iff.symm.trans PositiveReportSupport.reference_iff)

theorem reference_transfer {R S : SourceTableSemantics.Reader}
    (same : ∀ {t : Term}, t.Closed → R t = S t)
    (ok : Represents R closedInputs o ∧ ReferenceAdequate (paired R) o obs) :
    Represents S closedInputs o ∧ ReferenceAdequate (paired S) o obs := by
  have rep : Represents S closedInputs o := by
    intro A t ct fs r
    have eq : SourceTableSemantics.Fires R t = SourceTableSemantics.Fires S t := by
      have ju : SourceTableSemantics.Justifies R t = SourceTableSemantics.Justifies S t := by
        unfold SourceTableSemantics.Justifies
        rw [same (t := t) ct]
      unfold SourceTableSemantics.Fires
      rw [ju]
    rw [← eq]
    exact ok.1 ct fs r
  exact ⟨rep,rep.answers,ok.2.initialWF,ok.2.sound,ok.2.frozenComplete⟩

/-- Equivalence of the reference requirements themselves, without
    postulating a physical machine, an observer for it, or a cost bound. -/
theorem requirements_iff (obs : ReferenceObservation) :
    Requirements LocalCutHistory.combined obs ↔ Requirements sourceReports obs := by
  rw [← reference_iff,← reference_iff]
  constructor
  · rintro ⟨o,h⟩
    exact ⟨o,reference_transfer (fun ct => readers ct) h⟩
  · rintro ⟨o,h⟩
    exact ⟨o,reference_transfer (fun ct => (readers ct).symm) h⟩

/-- The very same oracle, candidate machine, readback and bound satisfy
    both presentations, including schedules that keep residual BK data. -/
theorem implementation_iff (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    (Represents (reader (confirmed LocalCutHistory.combined)) closedInputs o ∧
      MeetsSpec (paired (reader (confirmed LocalCutHistory.combined))) o B I phys F obs) ↔
    (Represents (reader (confirmed sourceReports)) closedInputs o ∧
      MeetsSpec (paired (reader (confirmed sourceReports))) o B I phys F obs) :=
  ⟨LampingCheckpointWires.transfer_closed (fun ct => readers ct),
   LampingCheckpointWires.transfer_closed (fun ct => (readers ct).symm)⟩

end S8S10.PortOrigin.ConfirmedLampingSpec
