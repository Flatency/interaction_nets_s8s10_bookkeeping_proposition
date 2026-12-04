import S8S10.HiddenCutMixedAudit

namespace S8S10.PortOrigin.HiddenCutMixed

open HiddenCutGap (source result closed)
open HiddenCutPlacements (place mask)
open ProducerBindingTransport (key)
open Schedule (Trace Unlabelled MaximalRun)
open ResidualCutReference (reports)
open SourceReportSchedules (Selects reader)

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

private theorem certificate (m : Fin 16) :
    let A := place m
    let z := stop A
    TerminalReportTables.Decisions reports A source z.past.reverse z ∧
      z.past.reverse.length = steps A ∧ Readback.graphRoot? (graphOf z.net) = some result := by
  let A := place m
  let z := stop A
  have checks := checked m
  simp only [audit,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at checks
  obtain ⟨⟨⟨⟨terminal,root⟩,len⟩,_⟩,tested⟩ := checks
  refine ⟨⟨?_,(ref_terminal_iff ann z).mp (ReferenceDriver.next_none.mp terminal),?_⟩,len,root⟩
  · obtain ⟨_,steps_⟩ := ReferenceDriver.repeat_prefix ann 21 (refInit A source)
    obtain ⟨fs,path,_⟩ := steps_.labels
    change Trace (RefFire ann) fs (refInit A source) z at path
    have hist : z.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
    have eq : z.past.reverse = fs := (congrArg List.reverse hist).trans (List.reverse_reverse _)
    exact ⟨ann,eq.symm ▸ path⟩
  · intro c incl
    obtain ⟨bit,has⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tested c incl)
    obtain ⟨k,named,has⟩ := (Option.any_eq_true ..).mp has
    obtain ⟨e,found,h⟩ := (Option.any_eq_true ..).mp has
    have lex : Selects ResidualCutReports.reports source (compileRoot A source) k true :=
      ⟨_,_,⟨[[.fn]],HiddenCutRepair.before,e,by decide +kernel,(Option.some_get _).symm,found,rfl,rfl⟩,
        (ResidualCutReports.choice found).trans (beq_iff_eq.mp h)⟩
    exact ⟨k,named,fun _ => (ResidualCutReference.at_residual closed (Readback.graphInput_compile A closed) lex).trans (by rw [bit])⟩

theorem steps_mask (A : Placement) : steps (place (mask A)) = steps A := by
  have eq := HiddenCutPlacements.unpack (A []) (A [.fn]) (A [.fn,.arg,.body]) (A [.arg,.body,.body])
  simp only [HiddenCutPlacements.addresses,List.map_cons,List.map_nil,List.cons.injEq] at eq
  simp only [steps,HiddenCutPlacements.mask,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1]

/-- Each placement actually has a certified whole-net halt. The universal
    schedule statement below therefore has a terminating witness at every mask. -/
theorem certified (A : Placement) : ∃ fs z, TerminalReportTables.Decisions reports A source fs z ∧
    Trace (SourceTableSemantics.Fires (reader reports) source) fs (refInit A source) z ∧
    fs.length = steps A ∧ Readback.graphRoot? (graphOf z.net) = some result := by
  obtain ⟨cert,len,root⟩ := certificate (mask A)
  have valid : TerminalReportTables.Decisions reports A source _ _ := {
    raw := (HiddenCutPlacements.seed A).symm ▸ cert.raw
    terminal := cert.terminal
    choices := fun c mem => by
      rw [HiddenCutPlacements.compiled A]
      exact cert.choices c mem
  }
  exact ⟨_,_,valid,valid.paths.2,len.trans (steps_mask A),root⟩

/-- All APP/LAPP placements on the closed term, including mixed ones. No
    schedule bound is assumed for the quantified maximal runs. -/
theorem maximal (A : Placement)
    (tr : MaximalRun (Unlabelled (SourceTableSemantics.Fires (reader reports) source)) (refInit A source) out) :
    ∃ z, out = some (steps A,z) ∧ Readback.graphRoot? (graphOf z.net) = some result ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = result := by
  obtain ⟨cert,len,bare⟩ := certificate (mask A)
  rw [HiddenCutPlacements.seed A] at tr
  obtain ⟨z,fin,graph⟩ := cert.maximal closed tr
  rw [len,steps_mask] at fin
  have read : Readback.graphRoot? (graphOf z.net) = some result := (congrArg Readback.graphRoot? graph).trans bare
  refine ⟨z,fin,read,fun v => ?_⟩
  change RetainedRoot.atRoot (graphOf z.net) _ v ↔ v = result
  simp [RetainedRoot.atRoot,read,eq_comm]

end S8S10.PortOrigin.HiddenCutMixed
