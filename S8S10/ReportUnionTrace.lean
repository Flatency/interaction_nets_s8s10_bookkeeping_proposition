import S8S10.NativeHaltCriterion

namespace S8S10.PortOrigin.ReportUnionTrace

open DescendantWindowSpec (add)
open SourceReportSchedules (Reports Selects reader)
open PositiveReportSupport (OffDiagonal confirmed)
open SourceTableSemantics (Fires Justifies)
open ProducerBindingTransport (key)
open TraceSourceJoin (contacts)
open Schedule (Trace)
open TerminalReportTables (Decisions)

theorem off_iff : OffDiagonal (add D E) t g k ↔ OffDiagonal D t g k ∨ OffDiagonal E t g k := by
  constructor
  · rintro ⟨xs,w,old | extra,pos⟩
    · exact .inl ⟨xs,w,old,pos⟩
    · exact .inr ⟨xs,w,extra,pos⟩
  · rintro (⟨xs,w,old,pos⟩ | ⟨xs,w,extra,pos⟩)
    · exact ⟨xs,w,.inl old,pos⟩
    · exact ⟨xs,w,.inr extra,pos⟩

theorem comm_iff : Selects (confirmed (add D E)) t g k false ↔
    Selects (confirmed D) t g k false ∨ Selects (confirmed E) t g k false := by
  simp only [PositiveReportSupport.comm_iff,SharedInputGraphSpec.selects_add]

theorem ann_iff : Selects (confirmed (add D E)) t g k true ↔
    (Selects (confirmed D) t g k true ∧ ¬ OffDiagonal E t g k) ∨
    (Selects (confirmed E) t g k true ∧ ¬ OffDiagonal D t g k) := by
  simp only [PositiveReportSupport.ann_iff,SharedInputGraphSpec.selects_add,off_iff,not_or]
  grind

/-- This needs no total report on the new side. A single off-diagonal
    binding, even in a partial table, invalidates a formerly admitted ANN. -/
theorem old_choice (old : Selects (confirmed D) t g k b) :
    Selects (confirmed (add D E)) t g k b ↔ (b = true → ¬ OffDiagonal E t g k) := by
  cases b with
  | false => exact iff_of_true (comm_iff.mpr (.inl old)) (fun h => Bool.noConfusion h)
  | true =>
    constructor
    · intro inBoth _; exact fun bad => (PositiveReportSupport.ann_iff.mp inBoth).2 (off_iff.mpr (.inr bad))
    · intro no; exact ann_iff.mpr (.inl ⟨old,no rfl⟩)

/-- Look up the old physical contact by its producer, and ask only about
    a newly witnessed positive binding at the crossing of distinct arms. -/
def Compatible (E : Reports) (t : Term) (past fs : List Frame) : Prop :=
  ∀ c ∈ contacts past fs, c.answer = true → ∀ k, key c.state c.positive c.negative = some k →
    ¬ OffDiagonal E t c.state.initialNet k

/-- Exact preservation of an arbitrary previously legal finite prefix.
    No assumption on the source, the extent of the new reader, normality,
    or unrelated producer keys. There is no need to compare raw tables. -/
theorem trace_iff (path : Trace (Fires (reader (confirmed D)) t) fs r z) :
    Trace (Fires (reader (confirmed (add D E))) t) fs r z ↔ Compatible E t r.past fs := by
  constructor
  · intro longer c mem bit k named
    have new_ := (SharedInputGraphSpec.named _ named).mp (SourceReportSchedules.explained longer c mem)
    have old := (SharedInputGraphSpec.named _ named).mp (SourceReportSchedules.explained path c mem)
    exact ((old_choice old).mp new_) bit
  · intro compat
    apply SourceTableSemantics.realize (SourceReportSchedules.canonical_trace (PositiveReportSupport.consistent D) path)
    intro c mem
    have old := SourceReportSchedules.explained path c mem
    obtain ⟨_,_,⟨k,named,_⟩,_⟩ := SourceReportSchedules.explained path c mem
    rw [SharedInputGraphSpec.named _ named] at old ⊢
    exact (old_choice old).mpr (fun b => compat c mem b k named)

/-- A whole-net halt remains a certificate precisely when the new
    source incidence does not rule out an ANN actually used on its trace. -/
theorem certificate_iff (old : Decisions (confirmed D) A t fs z) :
    Decisions (confirmed (add D E)) A t fs z ↔ Compatible E t [] fs := by
  rw [NativeHaltCriterion.decisions_iff (PositiveReportSupport.consistent (add D E))]
  change (Trace _ _ _ _ ∧ _) ↔ _
  exact ⟨fun h => (trace_iff old.paths.2).mp h.1,fun h => ⟨(trace_iff old.paths.2).mpr h,old.terminal⟩⟩

end S8S10.PortOrigin.ReportUnionTrace
