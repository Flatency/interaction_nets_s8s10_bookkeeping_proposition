import S8S10.ReportReferenceCriteria
import S8S10.OracleSpecTransport

namespace S8S10.PortOrigin.ReportBookkeepingProblem

open Schedule (Steps Trace Terminal)
open SourceReportSchedules (Reports reader completion)
open SourceTableReference (paired)
open ReachableSourceReference (Represents closedInputs)
open ReportReferenceCriteria (Checks)
open PhysicalAddressReadback (Structural Halt)
open LampingProjection (LampingResult)

/-- The identifying oracle can be replaced by the mathematical completion
    of the chosen reports, even in the physical refinement and cost bound.
    Only answers at live pairs on closed compiled inputs are compared. -/
theorem canonical (rep : Represents (reader D) closedInputs o) :
    Represents (reader D) closedInputs (completion D) ∧ OracleTransport.AgreeOnRuns o (completion D) := by
  obtain ⟨cov,agree⟩ := ReportReferenceCriteria.exists_policy_iff.mp ⟨o,rep⟩
  have other : Represents (reader D) closedInputs (completion D) := ReportReferenceCriteria.exact_policy cov agree
  refine ⟨other,?_⟩
  intro A t r n ct pre p q live
  obtain ⟨fs,tr,_⟩ := pre.labels
  let s : SourceDecisionView.Site (reader D) closedInputs := ⟨A,t,ct,fs,r,p,q,(rep ct _ _).mp tr,live⟩
  have seen := (ReachableSourceReference.represents_iff.mp rep s (o r p q)).mpr rfl
  exact ((ReachableSourceReference.represents_iff.mp other s _).mp seen).symm

/-- One attained execution per terminating input and placement. The bound
    counts all initial managers and all physical charges. The second
    argument of F is attained native work, independent of driver fuel. -/
def Measured (D : Reports) (B : Implementation L M) (phys : Observer L M) (F : Cost.Bound) : Prop :=
  ∀ A t (ct : t.Closed), (∃ fuel r, ReferenceDriver.finish? (completion D) fuel (refInit A t) = some r) →
    ∃ cs h, Trace (LiveFire B) cs (start B A t ct) h ∧ Terminal (RunStep B) h ∧
      (∀ v, phys h.val v ↔ LampingResult t v) ∧
      Cost.work (managerCount (B.initial A t)) cs ≤ F (compileRoot A t).nodes.length (cs.filterMap Charge.commit).length

private theorem evaluated (structural : Structural o B I) (ct : t.Closed) :
    (∃ k r, Steps (RefStep o) k (refInit A t) r ∧ Terminal (RefStep o) r) ↔
      ∃ fuel r, ReferenceDriver.finish? o fuel (refInit A t) = some r := by
  constructor
  · rintro ⟨_,_,pre,stop⟩
    exact ⟨_,StructuralReferenceSchedules.driver_of_halt structural ct pre stop⟩
  · rintro ⟨_,_,hit⟩
    obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound hit
    exact ⟨_,_,pre,stop⟩

theorem measured_of_spec (met : MeetsSpec meaning (completion D) B I phys F obs) : Measured D B phys F := by
  obtain ⟨base,cost,sim,nets,sites⟩ := met
  have structural : Structural (completion D) B I := ⟨PhysicalAddressReadback.forget sim,nets,sites⟩
  intro A t ct done_
  obtain ⟨cs,h,path,stop,bound⟩ := (StructuralReferenceSchedules.cost_iff structural F).mp cost A t ct
    ((evaluated structural ct).mpr done_)
  obtain ⟨⟨w,got⟩,sound⟩ := completed_sound base sim ct path stop
  refine ⟨cs,h,path,stop,fun v => ?_,bound⟩
  rw [LampingProjection.lampingResult_iff ct]
  exact ⟨sound v,fun nf => (sound w got).unique nf ▸ got⟩

private theorem restore (structureOnly : Structural (completion D) B I)
    (base : ReferenceAdequate meaning (completion D) obs) (measured : Measured D B phys F) :
    MeetsSpec meaning (completion D) B I phys F obs := by
  have cost : CostBound (completion D) B F := by
    apply (StructuralReferenceSchedules.cost_iff structureOnly F).mpr
    intro A t ct halted
    obtain ⟨_,_,path,stop,_,bound⟩ := measured A t ct ((evaluated structureOnly ct).mp halted)
    exact ⟨_,_,path,stop,bound⟩
  have correct (h : Halt B) (v : Term) : phys h.state.val v ↔ h.t.NormalFormOf v := by
    have refHalt := (StructuralReferenceSchedules.halts_iff structureOnly h.closed).mpr ⟨_,_,h.trace,h.stop⟩
    obtain ⟨_,g,path,stop,read,_⟩ := measured h.placement h.t h.closed ((evaluated structureOnly h.closed).mp refHalt)
    have endEq : h.state = g := (PhysicalSquare.same_cost h.trace path h.stop stop 0).1
    rw [endEq]
    exact (read v).trans (LampingProjection.lampingResult_iff h.closed)
  obtain ⟨sim,nets,sites⟩ := structureOnly
  exact ⟨base,cost,PhysicalAddressReadback.restore sim base correct,fun r g h => nets r g h.1,sites⟩

/-- Exact characterization for any externally fixed finite-history report
    relation, observers, local implementation, interpretation and bound.
    Does not assert coverage of a particular decoder or existence of a BK. -/
theorem specification_iff (D : Reports) (obs : ReferenceObservation) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader D) closedInputs o ∧ MeetsSpec (paired (reader D)) o B I phys F obs) ↔
      Checks D obs ∧ Structural (completion D) B I ∧ Measured D B phys F := by
  constructor
  · rintro ⟨o,rep,met⟩
    obtain ⟨canon,same⟩ := canonical rep
    have changed := same.meets_iff.mp met
    obtain ⟨_,_,sim,nets,sites⟩ := changed
    exact ⟨(ReportReferenceCriteria.reference_iff D obs).mp ⟨canon,(same.meets_iff.mp met).1⟩,
      ⟨PhysicalAddressReadback.forget sim,nets,sites⟩,measured_of_spec (same.meets_iff.mp met)⟩
  · rintro ⟨checks,structureOnly,actual⟩
    obtain ⟨rep,base⟩ := (ReportReferenceCriteria.reference_iff D obs).mpr checks
    exact ⟨_,rep,restore structureOnly base actual⟩

end S8S10.PortOrigin.ReportBookkeepingProblem
