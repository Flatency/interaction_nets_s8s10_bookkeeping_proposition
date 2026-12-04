import S8S10.NativeCommD0Ann
import S8S10.CompleteKeyReferenceCore

namespace S8S10.PortOrigin.NativeCommD0Lift
open NativeAnnLastWitness (source s0 s4)

/-- The actual live pair has a complete producer name, independently of the
report or the next decision. -/
theorem named : ∃ k, CompleteMeetingKeys.key source s4 14 15 = some k := by
  have closed : source.Closed := NativeAnnLastWitness.closed
  have positive : (14,Tag.dupPos) ∈ s4.net.nodes := by decide +kernel
  have negative : (15,Tag.dupNeg) ∈ s4.net.nodes := by decide +kernel
  obtain ⟨p,hp⟩ := (CompleteMeetingKeys.resident closed NativeCommBodyFixture.compiled_prefix).mp positive
  obtain ⟨n,hn⟩ := (CompleteMeetingKeys.resident closed NativeCommBodyFixture.compiled_prefix).mp negative
  exact ⟨(p,n),CompleteMeetingKeys.key_iff.mpr ⟨hp,hn⟩⟩

/-- At the complete-key public entry, ANN is justified and COMM is not.
This quantifies over every admissible report, including partial reports. -/
theorem justifies_iff (b : Bool) :
    SourceTableSemantics.Justifies
      (CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning))
      source s4 14 15 b ↔ b = true := by
  obtain ⟨k,hk⟩ := named
  have initial : s4.initialNet = s0.net := by decide +kernel
  simp only [SourceTableSemantics.Justifies,CompleteKeyReference.report_iff hk,
    SourceReportSchedules.reader,NativeCommBodyFixture.named,Option.some.injEq,
    exists_eq_left',initial]
  exact NativeCommD0Ann.selects_iff b

/-- The original generic lift/report_iff transfers the already established
D0 observation at this actual pair. The lift adds no source report. -/
theorem public_ann : SourceTableSemantics.Fires
    (CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning))
    source s4 NativeAnnLastWitness.f4 NativeAnnLastWitness.s5 := by
  apply SourceTableSemantics.of_justified NativeAnnLastWitness.fire4
  intro b h
  obtain ⟨xs,rows,report,choice⟩ := NativeCommD0Ann.public_ann.2 b h
  obtain ⟨k,hk⟩ := named
  exact ⟨xs,rows,(CompleteKeyReference.report_iff hk).mpr report,choice⟩

/-- A genuine five-step source-justified trace, including the final ANN,
under the public complete-key reader D0 = lift GeneralPortReference.meaning. -/
theorem public_prefix_ann : Schedule.Trace
    (SourceTableSemantics.Fires
      (CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning)) source)
    [NativeAnnLastWitness.f0,NativeAnnLastWitness.f1,NativeAnnLastWitness.f2,
     NativeAnnLastWitness.f3,NativeAnnLastWitness.f4] s0 NativeAnnLastWitness.s5 := by
  have path := NativeCommBodyFixture.public_prefix
    (CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning))
  cases path with | cons e0 rest =>
    cases rest with | cons e1 rest =>
      cases rest with | cons e2 rest =>
        cases rest with | cons e3 rest =>
          cases rest
          exact .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons public_ann .nil))))
end S8S10.PortOrigin.NativeCommD0Lift
