import S8S10.GroupedResidualReports
import S8S10.GroupedResidualLamping

namespace S8S10.PortOrigin.GroupedResidualSpec

open SourceReportSchedules (Reports reader)
open DescendantWindowSpec (add)
open PositiveReportSupport (confirmed Requirements)
open GroupedResidualReports (interpretation)
open FiniteSourceHistory (initial run)
open ReachableSourceReference (Represents closedInputs)
open SourceTableReference (paired)

/-- Query the transported wires of the initial Lamping graph in all
    cells of one source checkpoint. Shape and occupancy stay separate. -/
def graphResidual : Reports := fun t g k ps w => ∃ pins s, GroupedResidualPins.decode g k = some pins ∧
  run (initial t) ps = some s ∧ GroupedResidualLamping.GraphCells t ps s pins.positive.get pins.negative.get w ∧
  ∀ i j, (w i j).isSome = true

theorem graph_iff (ct : t.Closed) : graphResidual t g k ps w ↔ GroupedResidualReports.reports t g k ps w := by
  constructor
  · rintro ⟨pins,s,named,ran,read,total⟩
    exact ⟨pins,s,named,ran,(GroupedResidualLamping.graph_iff ct ran).mp read,total⟩
  · rintro ⟨pins,s,named,ran,read,total⟩
    exact ⟨pins,s,named,ran,(GroupedResidualLamping.graph_iff ct ran).mpr read,total⟩

abbrev graphRaw := add LocalCutHistory.combined graphResidual
abbrev sourceRaw := add ConfirmedLampingSpec.sourceReports GroupedResidualReports.reports

theorem graph_rows (ct : t.Closed) : confirmed graphRaw t g k ps w ↔ interpretation t g k ps w :=
  ConfirmedLampingSpec.confirmed_congr (fun _ _ => or_congr Iff.rfl (graph_iff ct))

theorem source_rows (ct : t.Closed) : interpretation t g k ps w ↔ confirmed sourceRaw t g k ps w :=
  ConfirmedLampingSpec.confirmed_congr (fun _ _ => or_congr (ConfirmedLampingSpec.raw_rows ct) Iff.rfl)

private theorem readers {t : Term} (ct : t.Closed) : reader (confirmed graphRaw) t = reader (confirmed sourceRaw) t := by
  funext r p n ps w
  simp only [reader,graph_rows ct,source_rows ct]

/-- One reference specification: all closed inputs, both representations
    of the sources, and the same observation (which may retain BK data). -/
theorem requirements_iff (obs : ReferenceObservation) : Requirements graphRaw obs ↔ Requirements sourceRaw obs := by
  rw [← ConfirmedLampingSpec.reference_iff,← ConfirmedLampingSpec.reference_iff]
  constructor
  · rintro ⟨o,ok⟩
    exact ⟨o,ConfirmedLampingSpec.reference_transfer (fun ct => readers ct) ok⟩
  · rintro ⟨o,ok⟩
    exact ⟨o,ConfirmedLampingSpec.reference_transfer (fun ct => (readers ct).symm) ok⟩

theorem implementation_iff (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    (Represents (reader (confirmed graphRaw)) closedInputs o ∧ MeetsSpec (paired (reader (confirmed graphRaw))) o B I phys F obs) ↔
    (Represents (reader (confirmed sourceRaw)) closedInputs o ∧ MeetsSpec (paired (reader (confirmed sourceRaw))) o B I phys F obs) :=
  ⟨LampingCheckpointWires.transfer_closed (fun ct => readers ct),
   LampingCheckpointWires.transfer_closed (fun ct => (readers ct).symm)⟩

end S8S10.PortOrigin.GroupedResidualSpec
