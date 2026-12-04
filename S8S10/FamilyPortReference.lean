import S8S10.FamilyPortReports

namespace S8S10.PortOrigin.FamilyPortReference

open SourceReportSchedules (Reports reader Selects)
open SourceTableSemantics (Justifies)
open SourceDecisionView (Site Covered)
open PositiveReportSupport (confirmed)
open ReachableSourceReference (Represents closedInputs)

abbrev ordinary (D : PortHistory.Decoder) := PortHistorySelection.raw D

/-- One whole-round source witness for the already justified decision, at
    each reachable waiting pair of the ordinary reader. It can use other
    source steps and need not reproduce the original report. -/
def Witnesses (D : PortHistory.Decoder) : Prop :=
  ∀ (c : Site (reader (confirmed (ordinary D))) closedInputs) d, c.allows d →
    Justifies (reader (FamilyPortReports.raw D)) c.term c.state c.positive c.negative d

private theorem witnessed (ct : t.Closed) (old : Justifies (reader (confirmed (ordinary D))) t r p n d) :
    Justifies (reader (confirmed (ActualPortReports.raw D))) t r p n d ↔
      Justifies (reader (FamilyPortReports.raw D)) t r p n d := by
  have named := old
  obtain ⟨_,_,⟨k,id_,_⟩,_⟩ := named
  simp only [SharedInputGraphSpec.named _ id_] at old ⊢
  have positive : Selects (ActualPortReports.raw D) t r.initialNet k d ↔ Selects (FamilyPortReports.raw D) t r.initialNet k d := by
    simp only [Selects,FamilyPortReports.exact ct]
  exact ⟨fun yes => positive.mp (PositiveReportSupport.forget yes),
    fun has => ActualPortReports.confirm ct old (positive.mpr has)⟩

/-- Under coverage, this is the exact remaining obligation between ordinary
    source histories and physical graph windows. Lost partial source scripts
    need no individual replay. Their positive decisions must still be witnessed. -/
theorem agreement (total : Covered (reader (confirmed (ordinary D))) closedInputs) :
    ReachablePortAgreement.Same (reader (confirmed (ordinary D))) (reader (confirmed (ActualPortReports.raw D))) closedInputs ↔
      Witnesses D := by
  constructor
  · intro eq c d old
    exact (witnessed c.allowed old).mp ((eq c d).mp old)
  · intro has c d
    constructor
    · intro old
      exact (witnessed c.allowed old).mpr (has c d old)
    · intro actual
      obtain ⟨b,old⟩ := total c
      have yes := (witnessed c.allowed old).mpr (has c b old)
      obtain ⟨_,_,⟨_,id_,_⟩,_⟩ := yes
      have eq := PositiveReportSupport.consistent (ActualPortReports.raw D)
        ((SharedInputGraphSpec.named _ id_).mp actual)
        ((SharedInputGraphSpec.named _ id_).mp ((witnessed c.allowed old).mpr (has c b old)))
      exact eq.symm ▸ old

theorem same_oracle (prior : Represents (reader (confirmed (ordinary D))) closedInputs o) :
    Represents (reader (confirmed (ActualPortReports.raw D))) closedInputs o ↔ Witnesses D := by
  have total : Covered (reader (confirmed (ordinary D))) closedInputs := fun c =>
    ⟨_,(ReachableSourceReference.represents_iff.mp prior c _).mpr rfl⟩
  exact (ReachablePortAgreement.exact_iff prior).trans (agreement total)

/-- Source witnesses suffice even when changing to a root observer that
    retains BK. Its only additional obligation is on actual whole-net halts. -/
theorem reference (base : Represents (reader (confirmed (ordinary D))) closedInputs o ∧
    ReferenceAdequate (SourceTableReference.paired (reader (confirmed (ordinary D)))) o model) :
    (Represents (reader (confirmed (ActualPortReports.raw D))) closedInputs o ∧
      ReferenceAdequate (SourceTableReference.paired (reader (confirmed (ActualPortReports.raw D)))) o obs) ↔
    Witnesses D ∧ ∀ {A t n r v}, t.Closed → Schedule.Steps (RefStep o) n (refInit A t) r →
      Schedule.Terminal (RefStep o) r → model.denotes r v → obs.denotes r v := by
  have total : Covered (reader (confirmed (ordinary D))) closedInputs := fun c =>
    ⟨_,(ReachableSourceReference.represents_iff.mp base.1 c _).mpr rfl⟩
  rw [ReachablePortAgreement.change_reference base,agreement total]

/-- All physical obligations, including allocation charges, stay attached
    to the original oracle. Only positive round witnesses need to be added. -/
theorem implementation {B : Implementation L M} {I : Interpretation L M} {phys : Observer L M}
    (base : Represents (reader (confirmed (ordinary D))) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (confirmed (ordinary D)))) o B I phys F obs) :
    (Represents (reader (confirmed (ActualPortReports.raw D))) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (confirmed (ActualPortReports.raw D)))) o B I phys F obs) ↔ Witnesses D := by
  refine ⟨fun h => (same_oracle base.1).mp h.1,fun w => ?_⟩
  have actual : Represents (reader (confirmed (ActualPortReports.raw D))) closedInputs o := (same_oracle base.1).mpr w
  exact (ReachablePortAgreement.implementation ((ReachablePortAgreement.exact_iff base.1).mp actual)).mp base

end S8S10.PortOrigin.FamilyPortReference

