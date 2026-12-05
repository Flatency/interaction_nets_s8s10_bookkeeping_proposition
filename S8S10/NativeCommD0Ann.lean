import S8S10.NativeCommD0Grouped
import S8S10.GeneralPortReference
import S8S10.CopiedReturnCalls

namespace S8S10.PortOrigin.NativeCommD0Ann
open NativeAnnLastWitness (source s0 s4)
open NativeCommBodyFixture (key script rows)
open NativeCommD0Shapes

private theorem no_returns : ¬ BinderReturnReference.returns source s0.net key ps table := by
  rintro ((⟨⟨f,found,_⟩,_⟩ | ⟨p,_,found,_⟩) | ⟨f,_,_,_,_,_,found,_⟩)
  · rw [no_return] at found; cases found
  · have absent : IdentityCallerWindow.decode source s0.net key = none := rfl
    rw [absent] at found; cases found
  · rw [no_return] at found; cases found

/-- Every raw report at the actual compiled contact is cross-free, including
reports with missing cells and reports which select neither patch. -/
theorem no_raw_cross : ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw source s0.net key := by
  rintro ⟨ps,table,((((((early|copied)|local_)|later)|body)|sp)|extra),i,j,off,occupied⟩
  · change BinderReturnReference.reports source s0.net key ps table at early
    rcases early with (((native_|initial_)|grouped)|ret)
    · rcases native_ with ⟨_,a,_,found,_⟩ | ⟨_,p,_,_,_,found,_⟩
      · rw [no_native] at found; cases found
      · rw [no_birth] at found; cases found
    · exact NativeCommD0Initial.computed_no_cross ⟨ps,table,initial_,i,j,off,occupied⟩
    · exact NativeCommD0Grouped.no_graph_cross ⟨ps,table,grouped,i,j,off,occupied⟩
    · exact no_returns ret
  · exact CopiedReturnCalls.silent (j := false) (.inl (no_copy false)) copied
  · exact NativeCommD0Local.local_no_cross ⟨ps,table,local_,i,j,off,occupied⟩
  · obtain ⟨_,_,found,_⟩ := later
    rw [no_residual] at found; cases found
  · obtain ⟨_,_,_,_,_,found,_⟩ := body
    rw [no_eager] at found; cases found
  · exact NativeCommBodyFixture.no_partial_cross ⟨ps,table,sp,i,j,off,occupied⟩
  · exact NativeCommD0Fixture.no_extra_cross ⟨ps,table,extra,i,j,off,occupied⟩

/-- No raw or confirmed COMM report is possible at this key. -/
theorem no_raw_comm : ¬ SourceReportSchedules.Selects GeneralPortReference.raw source s0.net key false := by
  rintro ⟨ps,table,reported,selected⟩
  have occupied := (((BindingChoice.select_eq_some_iff ..).mp selected).2 false).mpr rfl false true
  exact no_raw_cross ⟨ps,table,reported,false,true,by decide,occupied.mp (Patch.supports_comm false true)⟩

/-- The diagonal table was independently calculated from one actual source
beta. Universal confirmation now ranges over the full GeneralPortReference. -/
theorem confirmed_report : GeneralPortReference.meaning source s0.net key script rows := by
  refine ⟨.inl (.inr (.inl NativeCommBodyFixture.diagonal_report.1)),?_⟩
  intro ps other reported i j occupied
  by_cases eq : i = j
  · subst j
    cases i <;> unfold BindingChoice.binding <;> decide +kernel
  · exact (no_raw_cross ⟨ps,other,reported,i,j,eq,occupied⟩).elim

theorem selects_iff (b : Bool) :
    SourceReportSchedules.Selects GeneralPortReference.meaning source s0.net key b ↔ b = true := by
  cases b with
  | false =>
    constructor
    · rintro ⟨ps,table,reported,selected⟩
      exact (no_raw_comm ⟨ps,table,reported.1,selected⟩).elim
    · intro h; cases h
  | true => exact ⟨fun _ => rfl,fun _ => ⟨script,rows,confirmed_report,NativeCommBodyFixture.diagonal_report.2⟩⟩

theorem public_ann : SourceTableSemantics.Fires
    (SourceReportSchedules.reader GeneralPortReference.meaning)
    source s4 NativeAnnLastWitness.f4 NativeAnnLastWitness.s5 := by
  apply SourceTableSemantics.of_justified NativeAnnLastWitness.fire4
  intro b h
  change some true = some b at h
  cases h
  have initial : s4.initialNet = s0.net := by decide +kernel
  exact ⟨script,rows,⟨key,NativeCommBodyFixture.named,initial.symm ▸ confirmed_report⟩,
    NativeCommBodyFixture.diagonal_report.2⟩

theorem public_prefix_ann : Schedule.Trace
    (SourceTableSemantics.Fires (SourceReportSchedules.reader GeneralPortReference.meaning) source)
    [NativeAnnLastWitness.f0,NativeAnnLastWitness.f1,NativeAnnLastWitness.f2,
     NativeAnnLastWitness.f3,NativeAnnLastWitness.f4] s0 NativeAnnLastWitness.s5 := by
  have path := NativeCommBodyFixture.public_prefix (SourceReportSchedules.reader GeneralPortReference.meaning)
  cases path with | cons e0 rest =>
    cases rest with | cons e1 rest =>
      cases rest with | cons e2 rest =>
        cases rest with | cons e3 rest =>
          cases rest
          exact .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons public_ann .nil))))
end S8S10.PortOrigin.NativeCommD0Ann
