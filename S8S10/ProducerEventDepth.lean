import S8S10.FiniteSourceReportDepth
import S8S10.ProducerEventFamilyExamples

namespace S8S10.PortOrigin.ProducerEventDepth

open Schedule (Steps Trace)
open ReferenceExamples (omega)
open CompleteMeetingKeys (key)
open CompleteKeyReference (reader)
open ProducerEventFamilies (reports)
open FiniteSourceReportDepth (bounded)
open SourceTableSemantics (Justifies Fires)
open OmegaAuditedOrigins (Shape Names seed stop frames contacts level recognize nine)
open ProducerEventFamilyExamples (selected_shape audited_name)

/-- At a named physical contact of generation k, one needs exactly k+1
    source contractions for the unique supported answer. This applies on
    every native prefix that exposes the same producers. -/
theorem named_depth (pre : Steps (RefStep o) len seed r) (id : key omega r p q = some nm)
    (named : Names nm s) (initial : s = .crossing 0 → nm = ProducerShellFrontier.firstKey) :
    Justifies (reader (bounded reports n)) omega r p q b ↔
      level s + 1 ≤ n ∧ s.choice = some b := by
  have length : s.script.length = level s + 1 := by
    cases s <;> simp [Shape.script,level,OmegaGenerationReport.steps]
  constructor
  · rintro ⟨xs,w,⟨tree,at_,short,seen⟩,choose⟩
    obtain ⟨rfl,_,bit⟩ := (selected_shape pre id named initial).mp ⟨⟨tree,at_,seen⟩,choose⟩
    exact ⟨length ▸ short,bit⟩
  · rintro ⟨short,bit⟩
    obtain ⟨⟨tree,at_,seen⟩,choose⟩ := (selected_shape pre id named initial).mpr ⟨rfl,rfl,bit⟩
    exact ⟨_,_,⟨tree,at_,length ▸ short,seen⟩,choose⟩

private theorem contact_depth (hc : c ∈ contacts) (read : recognize c = some s) :
    Justifies (reader (bounded reports n)) omega c.state c.positive c.negative c.answer ↔
      level s + 1 ≤ n := by
  obtain ⟨shape,nm,seen,id,named,initial,bit⟩ := audited_name c hc
  cases Option.some.inj (read.symm.trans seen)
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil (OmegaPrefixReplay.conservative_trace 24) c hc
  simp only [named_depth pre id named initial,bit,and_true]

/-- Three is the least per-contact source-depth bound admitting this
    entire 24-frame run. The third crossing supplies the lower bound. -/
theorem twenty_four_iff : Trace (Fires (reader (bounded reports n)) omega) frames seed stop ↔ 3 ≤ n := by
  constructor
  · intro path
    obtain ⟨_,c,hc,seen,_⟩ := ProducerEventFamilyExamples.nine_reports (s := .crossing 2) (by decide)
    exact (contact_depth hc seen).mp (SourceReportSchedules.explained path c hc)
  · intro enough
    apply SourceTableSemantics.realize (OmegaPrefixReplay.conservative_trace 24)
    intro c hc
    obtain ⟨s,_,seen,_⟩ := audited_name c hc
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp seen
    have mem : s ∈ nine := List.mem_of_find?_eq_some found
    have atMost : nine.all (fun shape => decide (level shape + 1 ≤ 3)) = true := by decide
    exact (contact_depth hc seen).mpr (Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp atMost s mem)) enough)

end S8S10.PortOrigin.ProducerEventDepth
