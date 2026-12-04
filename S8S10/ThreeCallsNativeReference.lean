import S8S10.ThreeCallsAllPlacements
import S8S10.PortDomainAdequacy
import S8S10.SourceReportHorizons

namespace S8S10.PortOrigin.ThreeCallsNativeReference

open Schedule (Trace Terminal MaximalRun)
open SourceTableSemantics (Fires)
open ThreeCallsIncidence (term identity closed)
open ThreeCallsAllPlacements (lexical waiting)
open FamilyWitnessErasure (sourceReports)
open BodyReturnPorts (pins)
open ReachableSourceReference (Represents)
open SourceReportSchedules (completion)

/-- All placements of the same source term use a single reference
    oracle defined from available source reports. -/
def inputs : SourceDecisionView.Inputs := fun _ t => t = term
noncomputable abbrev oracle := completion (sourceReports pins)

theorem consistent (locate : FamilyWitnessReference.Decoder) :
    SourceReportSchedules.Consistent (sourceReports locate) := by
  rintro _ _ _ _ _ ⟨_,_,⟨p,found,w⟩,sel⟩ ⟨_,_,⟨q,found',w'⟩,sel'⟩
  cases Option.some.inj (found.symm.trans found')
  cases CopyScopeHistory.developed_unique w w'
  exact Option.some.inj (sel.symm.trans sel')

theorem covered : SourceDecisionView.Covered lexical inputs := by
  rintro ⟨A,t,h,fs,r,i,j,tr,live⟩
  change t = term at h
  subst t
  obtain ⟨_,p,_,d,_,_,_,pick,⟨xs,w⟩,_⟩ := waiting tr live
  exact ⟨d,xs,p.cells,FamilyWitnessErasure.forget w,pick⟩

theorem represents : Represents lexical inputs oracle :=
  ((SourceReportSchedules.determined_iff (consistent pins)).mpr covered).represents
    (fun h => (show _ = term from h) ▸ closed) (fun _ _ _ => false)

theorem native_maximal (A : Placement) (schedule : MaximalRun (RefStep oracle) (refInit A term) out) :
    ∃ u, out = some ((ThreeCallsAllPlacements.run (refInit A term)).1.length,u) ∧
      graphOf u.net = graphOf (ThreeCallsAllPlacements.run (refInit A term)).2.net ∧
      Readback.graphRoot? (graphOf u.net) = some identity ∧
      ∀ v, Readback.graphRoot? (graphOf u.net) = some v ↔ term.NormalFormOf v := by
  obtain ⟨u,done_,same,root,nf⟩ := ThreeCallsAllPlacements.maximal A
    ((represents.maximal (show inputs A term from rfl)).mp schedule)
  exact ⟨u,done_,same,root,fun v => (nf v).trans (LampingProjection.lampingResult_iff closed)⟩

/-- Discharge the finite-stage source coverage obligation used in the
    public reference criterion on this family of all placements. -/
theorem stages : SourceReportHorizons.StagesPass (sourceReports pins) inputs
    (fun h => (show _ = term from h) ▸ closed) :=
  (SourceReportHorizons.covered_iff (consistent pins) (P := inputs) (fun h => (show _ = term from h) ▸ closed)).mp covered

end S8S10.PortOrigin.ThreeCallsNativeReference
