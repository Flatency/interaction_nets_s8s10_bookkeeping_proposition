import S8S10.BodyReportExtension
import S8S10.GroupedResidualSpec

namespace S8S10.PortOrigin.BodyReferencePresentation

open SourceReportSchedules (Reports reader)
open PositiveReportSupport (confirmed Requirements)
open DescendantWindowSpec (add)
open FiniteSourceHistory (run initial)
open ReachableSourceReference (Represents closedInputs)
open SourceTableReference (paired)

/-- Read both exposures from the input Lamping graph along one source script.
    Keep its split, both marked snapshots, and every literal cell. -/
def graphBody : Reports := fun t g k xs w =>
  ∃ pins pre suf s u, EagerBodyPins.decode g k = some pins ∧ xs = pre ++ suf ∧
    run (initial t) pre = some s ∧ run s suf = some u ∧
    EagerBodySources.GraphCells t pre suf s u pins.owner.get pins.gate.get pins.body.get w ∧
    ∀ i j, (w i j).isSome = true

theorem graph_iff (ct : t.Closed) :
    graphBody t g k xs w ↔ BodyReportExtension.fresh t g k xs w := by
  constructor
  · rintro ⟨pins,pre,suf,s,u,hit,split,start,steps,rows,total⟩
    exact ⟨pins,pre,suf,s,u,hit,split,start,steps,(EagerBodySources.graph_iff ct start steps).mp rows,total⟩
  · rintro ⟨pins,pre,suf,s,u,hit,split,start,steps,rows,total⟩
    exact ⟨pins,pre,suf,s,u,hit,split,start,steps,(EagerBodySources.graph_iff ct start steps).mpr rows,total⟩

abbrev graphRaw := add GroupedResidualSpec.graphRaw graphBody
abbrev sourceRaw := add GroupedResidualSpec.sourceRaw BodyReportExtension.fresh

theorem graph_raw (ct : t.Closed) : graphRaw t g k xs w ↔ BodyReportExtension.raw t g k xs w :=
  or_congr (or_congr Iff.rfl (GroupedResidualSpec.graph_iff ct)) (graph_iff ct)

theorem source_raw (ct : t.Closed) : BodyReportExtension.raw t g k xs w ↔ sourceRaw t g k xs w :=
  or_congr (or_congr (ConfirmedLampingSpec.raw_rows ct) Iff.rfl) Iff.rfl

/-- Confirmation ranges over every other raw script and literal table at the
    same key, including tables with no selected decision. -/
theorem graph_rows (ct : t.Closed) : confirmed graphRaw t g k xs w ↔ BodyReportExtension.meaning t g k xs w :=
  ConfirmedLampingSpec.confirmed_congr fun _ _ => graph_raw ct

theorem source_rows (ct : t.Closed) : BodyReportExtension.meaning t g k xs w ↔ confirmed sourceRaw t g k xs w :=
  ConfirmedLampingSpec.confirmed_congr fun _ _ => source_raw ct

theorem graph_readers {t : Term} (ct : t.Closed) :
    reader (confirmed graphRaw) t = reader BodyReportExtension.meaning t := by
  funext r p n ps w
  simp only [reader,graph_rows ct]

theorem source_readers {t : Term} (ct : t.Closed) :
    reader BodyReportExtension.meaning t = reader (confirmed sourceRaw) t := by
  funext r p n ps w
  simp only [reader,source_rows ct]

theorem readers {t : Term} (ct : t.Closed) : reader (confirmed graphRaw) t = reader (confirmed sourceRaw) t :=
  (graph_readers ct).trans (source_readers ct)

/-- Reference adequacy for a specified oracle and observation. -/
abbrev ReferenceFor (D : Reports) (o : Oracle) (obs : ReferenceObservation) :=
  Represents (reader (confirmed D)) closedInputs o ∧ ReferenceAdequate (paired (reader (confirmed D))) o obs

/-- The public implementation obligation at fixed machine, interpretation,
    physical observer, cost bound, and reference observation. -/
abbrev CandidateFor (D : Reports) (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :=
  Represents (reader (confirmed D)) closedInputs o ∧ MeetsSpec (paired (reader (confirmed D))) o B I phys F obs

private theorem fixed_reference {D E : Reports}
    (same : ∀ {t : Term}, t.Closed → reader (confirmed D) t = reader (confirmed E) t) :
    ReferenceFor D o obs ↔ ReferenceFor E o obs :=
  ⟨ConfirmedLampingSpec.reference_transfer (fun ct => same ct),
   ConfirmedLampingSpec.reference_transfer (fun ct => (same ct).symm)⟩

private theorem fixed_candidate {D E : Reports}
    (same : ∀ {t : Term}, t.Closed → reader (confirmed D) t = reader (confirmed E) t) :
    CandidateFor D o B I phys F obs ↔ CandidateFor E o B I phys F obs :=
  ⟨LampingCheckpointWires.transfer_closed (fun ct => same ct),
   LampingCheckpointWires.transfer_closed (fun ct => (same ct).symm)⟩

private theorem requirements {D E : Reports}
    (same : ∀ {t : Term}, t.Closed → reader (confirmed D) t = reader (confirmed E) t) :
    Requirements D obs ↔ Requirements E obs := by
  rw [← ConfirmedLampingSpec.reference_iff,← ConfirmedLampingSpec.reference_iff]
  exact exists_congr fun _ => fixed_reference same

theorem graph_reference (o : Oracle) (obs : ReferenceObservation) :
    ReferenceFor graphRaw o obs ↔ ReferenceFor BodyReportExtension.raw o obs := fixed_reference graph_readers

theorem source_reference (o : Oracle) (obs : ReferenceObservation) :
    ReferenceFor BodyReportExtension.raw o obs ↔ ReferenceFor sourceRaw o obs := fixed_reference source_readers

theorem reference_iff (o : Oracle) (obs : ReferenceObservation) :
    ReferenceFor graphRaw o obs ↔ ReferenceFor sourceRaw o obs := fixed_reference readers

theorem graph_requirements (obs : ReferenceObservation) :
    Requirements graphRaw obs ↔ Requirements BodyReportExtension.raw obs := requirements graph_readers

theorem source_requirements (obs : ReferenceObservation) :
    Requirements BodyReportExtension.raw obs ↔ Requirements sourceRaw obs := requirements source_readers

theorem requirements_iff (obs : ReferenceObservation) :
    Requirements graphRaw obs ↔ Requirements sourceRaw obs := requirements readers

theorem graph_implementation (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    CandidateFor graphRaw o B I phys F obs ↔ CandidateFor BodyReportExtension.raw o B I phys F obs :=
  fixed_candidate graph_readers

theorem source_implementation (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    CandidateFor BodyReportExtension.raw o B I phys F obs ↔ CandidateFor sourceRaw o B I phys F obs :=
  fixed_candidate source_readers

theorem implementation_iff (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    CandidateFor graphRaw o B I phys F obs ↔ CandidateFor sourceRaw o B I phys F obs := fixed_candidate readers

end S8S10.PortOrigin.BodyReferencePresentation
