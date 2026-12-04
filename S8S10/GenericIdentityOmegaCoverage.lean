import S8S10.GenericIdentityOmegaExample
import S8S10.SingleIdentityScheduleAudit

namespace S8S10.PortOrigin.GenericIdentityOmegaCoverage

open FrontCopyFanHistory (compareRequests)
open GenericIdentityOmegaExample (closed placement source)
open SingleIdentityScheduleAudit (audit lookup)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem verified : audit 1 40 placement source = true := by decide +kernel

/-- One complete charged trace suffices. Source windows for every redex
    in an arbitrary native prefix are supplied by the same reader. -/
theorem covered : NativeCoverageTree.Covered (lookup 1) compareRequests (refInit placement source) :=
  (NativeCoverageTree.check_iff.mp ((SingleIdentityScheduleAudit.audit_eq closed).symm.trans verified)).2

end S8S10.PortOrigin.GenericIdentityOmegaCoverage
