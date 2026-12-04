import S8S10.PortHistoryCases
import S8S10.CopiedGateReference

namespace S8S10.PortOrigin.GeneralPortReference

open SourceReportSchedules (Reports reader Selects)
open PositiveReportSupport (confirmed OffDiagonal)
open DescendantWindowSpec (add)

abbrev extra := PortHistory.reports PortHistory.sourceRead PortHistoryDecoder.decode
abbrev raw := add SparseReferenceSchedules.raw extra
abbrev meaning := confirmed raw
abbrev graphRaw := add SparseAccessSpecification.graphRaw (PortHistory.reports PortHistory.graphRead PortHistoryDecoder.decode)

theorem raw_eq (ct : t.Closed) : graphRaw t g k ps w ↔ raw t g k ps w :=
  or_congr (SparseAccessSpecification.raw_eq ct) (PortHistory.reports_eq ct)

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

theorem preserve (old : Selects SparseReferenceSchedules.meaning t g k d) (safe : d = true → ¬ OffDiagonal extra t g k) :
    ∀ b, Selects meaning t g k b ↔ b = d := by
  have known : Selects meaning t g k d := (ReportUnionTrace.old_choice old).mpr safe
  exact fun _ => ⟨fun h => PositiveReportSupport.consistent raw h known,fun h => h ▸ known⟩

theorem silent (dec : PortHistoryDecoder.decode g k = none) : Selects meaning t g k b ↔ Selects SparseReferenceSchedules.meaning t g k b := by
  have eq : ∀ ps w, raw t g k ps w ↔ SparseReferenceSchedules.raw t g k ps w :=
    fun _ _ => or_iff_left (PortHistorySelection.no_decode dec)
  simp only [Selects,meaning,SparseReferenceSchedules.meaning,ConfirmedLampingSpec.confirmed_congr eq]

theorem body_old (dec : GroupedLambdaSockets.fromKey g k = some tk)
    (atBody : PortHistoryDecoder.decode g k = some (.start (.body tk)))
    (bit : Selects SparseReferenceSchedules.meaning t g k d) : ∀ b, Selects meaning t g k b ↔ b = d := by
  apply preserve bit
  rintro rfl bad
  exact (PositiveReportSupport.ann_iff.mp bit).2
    (ReportUnionTrace.off_iff.mpr (.inr ((PortHistoryCases.body_off dec atBody).mp bad)))

/-- There is one generic producer traversal in the new relation. Every
    report from any of the three formerly separate readers occurs on the
    same source script with exactly its original cells. -/
theorem includes (rd : CopiedGateReference.raw t g k ps w) : raw t g k ps w := by
  rcases rd with (((older | op) | child) | copied)
  · exact .inl older
  · obtain ⟨tk,s,hit,leg,read⟩ := op
    exact .inr ((PortHistoryCases.operand hit).mpr ⟨tk,s,hit,leg,read⟩)
  · obtain ⟨b,tk,pre,suf,s,u,hit,more⟩ := child
    exact .inr ((PortHistoryCases.child hit).mpr ⟨b,tk,pre,suf,s,u,hit,more⟩)
  · obtain ⟨d,pre,suf,s,u,hit,more⟩ := copied
    exact .inr ((PortHistoryCases.copied hit).mpr ⟨d,pre,suf,s,u,hit,more⟩)

theorem expanded : add CopiedGateReference.raw extra t g k ps w ↔ raw t g k ps w := by
  exact ⟨fun h => h.elim includes Or.inr,fun h => h.elim (fun z => .inl (.inl (.inl (.inl z)))) Or.inr⟩

theorem preserves_specialized (old : Selects CopiedGateReference.meaning t g k d) (safe : d = true → ¬ OffDiagonal extra t g k) :
    ∀ b, Selects meaning t g k b ↔ b = d := by
  have kept := (ReportUnionTrace.old_choice (E := extra) old).mpr safe
  have yes : Selects meaning t g k d := by
    simpa only [Selects,ConfirmedLampingSpec.confirmed_congr (fun _ _ => expanded)] using kept
  exact fun b => ⟨fun h => PositiveReportSupport.consistent raw h yes,fun e => e ▸ yes⟩

/-- Replacing the old geometries by recursive windows can add a genuinely
    new constraint. A legal finite reference prefix is preserved exactly if
    it has no earlier ANN contradicted by one of those new observations. -/
theorem retains_trace (old : Schedule.Trace (SourceTableSemantics.Fires (reader CopiedGateReference.meaning) t) fs r z) :
    Schedule.Trace (SourceTableSemantics.Fires (reader meaning) t) fs r z ↔ ReportUnionTrace.Compatible extra t r.past fs := by
  have reader_eq : reader (confirmed (add CopiedGateReference.raw extra)) = reader meaning := by
    funext t a p n ps w; simp only [reader,meaning,ConfirmedLampingSpec.confirmed_congr (fun _ _ => expanded)]
  rw [← reader_eq]
  exact ReportUnionTrace.trace_iff (E := extra) old

end S8S10.PortOrigin.GeneralPortReference
