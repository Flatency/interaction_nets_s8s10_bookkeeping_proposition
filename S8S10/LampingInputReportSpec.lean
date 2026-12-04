import S8S10.ReportBookkeepingProblem
import S8S10.CopiedFanCoverage

namespace S8S10.PortOrigin.LampingInputReportSpec

open SourceReportSchedules (Reports reader completion)
open ReachableSourceReference (Represents closedInputs)
open SourceTableReference (paired)
open DescendantWindowSpec (add)
open ReportBookkeepingProblem (Measured)

/-- A single acceptance test. The left uses Flatency input-graph binding
    queries on the recognized classes. The right has only the finite source
    reports for those classes. All other reports and both observers stay
    fixed; the bound charges S8S10 work throughout. -/
theorem acceptance_iff (other : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let G := add InputGraphMeetingSpec.computed other
    let S := add InputGraphMeetingSpec.source other
    (∃ o, Represents (reader G) closedInputs o ∧ MeetsSpec (paired (reader G)) o B I phys F obs) ↔
      ReportReferenceCriteria.Checks S obs ∧ PhysicalAddressReadback.Structural (completion S) B I ∧
        Measured S B phys F := by
  dsimp only
  apply Iff.trans _ (ReportBookkeepingProblem.specification_iff _ obs B I phys F)
  exact exists_congr (fun o => InputGraphMeetingSpec.specification_iff other o B I phys F obs)

end S8S10.PortOrigin.LampingInputReportSpec
