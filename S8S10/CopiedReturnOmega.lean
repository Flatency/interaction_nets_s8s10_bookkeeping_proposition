import S8S10.CopiedProducerReports
import S8S10.ReturnCoverageAudit
import S8S10.ReturnCoverageSpec

namespace S8S10.PortOrigin.CopiedReturnOmega

open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires Justifies)
open ReferenceExamples (omega)
open OmegaEagerReaderGap (seed endpoint frames eager)
open ProducerBindingTransport (key)
open OmegaEagerCopy (pair expected)
open Schedule (Trace)

/-- Both reports remain available on every input and every producer key. -/
abbrev reports := DescendantWindowSpec.add BinderReturnReference.reports CopiedProducerReports.reports

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

theorem initial_prefix : Trace (Fires (reader reports) omega) frames seed endpoint :=
  SourceTableSemantics.mono_trace (fun ⟨k,named,hit⟩ => ⟨k,named,Or.inl hit⟩) ReturnCoverageAudit.prefix_

private abbrev input := compileRoot eager omega

/-- At the operand the old component has no report on any script. This
    gives equality of the full tables, beyond uniqueness of the choice. -/
theorem operand_reports :
    reports omega input (pair 1 true) ps rows ↔ ps = [[],[]] ∧ rows = expected 1 true := by
  have miss : ReturnCoverageAudit.missing omega input (pair 1 true) = true := by decide +kernel
  exact (or_iff_right (ReturnCoverageAudit.missing_no_report closed miss)).trans
    (CopiedProducerReports.omega_exact eager 1 true)

/-- The return decoder can also see the body encounter. Whenever it supplies
    a choice there it must select ANN, independently of the copied report. -/
theorem choices (operand : Bool) :
    Selects reports omega input (pair 1 operand) d ↔ d = true := by
  rw [SharedInputGraphSpec.selects_add,CopiedProducerReports.omega_choice]
  apply or_iff_right_of_imp
  cases operand with
  | false =>
    obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp
      (by decide +kernel : (MultiOwnerBodyReturn.fromKey omega input (pair 1 false)).isSome = true)
    exact fun old => ((ReturnCoverageSpec.decision_iff closed (Readback.graphInput_compile eager closed) found).mp old).1
  | true =>
    rintro ⟨_,_,read,_⟩
    exact (ReturnCoverageAudit.missing_no_report closed
      (by decide +kernel : ReturnCoverageAudit.missing omega input (pair 1 true) = true) read).elim

theorem named (base : r.initialNet = input) (site : key r p n = some (pair 1 operand)) :
    Justifies (reader reports) omega r p n d ↔ d = true := by
  rw [SharedInputGraphSpec.named _ site,base,choices]

def move (operand : Bool) : S8S10.PortOrigin.Trace.Move :=
  if operand then ⟨25,28,.dupPos,.dupNeg⟩ else ⟨29,21,.dupPos,.dupNeg⟩

theorem live (operand : Bool) : HistoryOracle.LiveFan endpoint (move operand).i (move operand).j ∧
    key endpoint (move operand).i (move operand).j = some (pair 1 operand) := by
  cases operand
  · exact ⟨OmegaEagerReaderGap.gap.1,OmegaEagerCopy.actual_keys.1⟩
  · exact ⟨OmegaEagerReaderGap.second_gap.1,OmegaEagerCopy.actual_keys.2⟩

theorem waiting :
    frames.length = 11 ∧ (TraceSourceJoin.contacts [] frames).map (·.answer) = [false,true,true,false] ∧
    Trace (Fires (reader reports) omega) frames seed endpoint ∧
    ∀ z, HistoryOracle.LiveFan endpoint (move z).i (move z).j ∧
      ∀ d, Justifies (reader reports) omega endpoint (move z).i (move z).j d ↔ d = true :=
  ⟨ReturnCoverageAudit.waiting.1,ReturnCoverageAudit.waiting.2.1,initial_prefix,
    fun z => ⟨(live z).1,fun _ => named (RefState.initialNet_of_steps OmegaEagerReaderGap.native.steps) (live z).2⟩⟩

/-- Delaying either live pair preserves every possible script and marked
    table, as well as its unique choice. The delay may use any source reader. -/
theorem delay (operand : Bool) (later : Trace (Fires Q omega) fs endpoint z)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ ((move operand).i,(move operand).j)) :
    HistoryOracle.LiveFan z (move operand).i (move operand).j ∧
    (∀ ps rows, reader reports omega z (move operand).i (move operand).j ps rows ↔
      reader reports omega endpoint (move operand).i (move operand).j ps rows) ∧
    ∀ d, Justifies (reader reports) omega z (move operand).i (move operand).j d ↔ d = true := by
  obtain ⟨active,id_⟩ := DynamicCopyExtension.waiting later skip
    (reference_compiled_wellFormed closed OmegaEagerReaderGap.native.steps) (live operand).1
  have same := DynamicCopyExtension.initial_on_trace later
  exact ⟨active,fun _ _ => by simp only [reader,id_,same],
    fun _ => named (same.trans (RefState.initialNet_of_steps OmegaEagerReaderGap.native.steps)) (id_.trans (live operand).2)⟩

private abbrev ann : Oracle := fun _ _ _ => true

def once (operand : Bool) := NativeCoverageTree.next ann endpoint (move operand)
def twice (operand : Bool) := NativeCoverageTree.next ann (once operand) (move (!operand))
def twoFrames (operand : Bool) :=
  let frame (r : RefState) (m : S8S10.PortOrigin.Trace.Move) := frameOf ann r m.i m.j m.a m.b
  [frame endpoint (move operand),frame (once operand) (move (!operand))]

/-- Both length-thirteen schedules fire the two newly certified interactions
    in the stated union. The constant ANN function here names these two
    concrete native rewrites, and supplies no source justification. -/
theorem both_orders (operand : Bool) :
    Trace (Fires (reader reports) omega) (frames ++ twoFrames operand) seed (twice operand) := by
  have first : move operand ∈ First.moves endpoint.net := by cases operand <;> decide +kernel
  have second : move (!operand) ∈ First.moves (once operand).net := by cases operand <;> decide +kernel
  have native₁ := NativeCoverageTree.next_fire (o := ann) first
  have native₂ := NativeCoverageTree.next_fire (o := ann) second
  have justify {r z : RefState} (b : Bool)
      (base : r.initialNet = input) (site : key r (move b).i (move b).j = some (pair 1 b))
      (next : RefFire ann r (frameOf ann r (move b).i (move b).j (move b).a (move b).b) z) :
      Fires (reader reports) omega r (frameOf ann r (move b).i (move b).j (move b).a (move b).b) z := by
    apply SourceTableSemantics.of_justified next
    intro d bit
    apply (named base site).mpr
    cases b <;> exact (Option.some.inj bit).symm
  have base := RefState.initialNet_of_steps OmegaEagerReaderGap.native.steps
  have e₁ := justify operand base (live operand).2 native₁
  have secondKey : key (once operand) (move (!operand)).i (move (!operand)).j = some (pair 1 (!operand)) := by
    cases operand <;> decide +kernel
  have e₂ := justify (!operand) (native₁.initialNet_eq.trans base) secondKey native₂
  exact initial_prefix.append (.cons e₁ (.cons e₂ .nil))

theorem same_graph : graphOf (twice false).net = graphOf (twice true).net :=
  OmegaEagerCopy.same_graph

end S8S10.PortOrigin.CopiedReturnOmega
