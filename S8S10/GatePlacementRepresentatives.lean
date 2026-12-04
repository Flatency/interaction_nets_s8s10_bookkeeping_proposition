import S8S10.GatePlacementAudit11

namespace S8S10.PortOrigin.GatePlacementCoverage

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The shared-subtree cache is checked against complete native executions.
    Its entries retain order as well as multiplicity on each representative. -/
theorem table_is_native (c : Core) : table c = nativeTable c := by
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide +kernel

end S8S10.PortOrigin.GatePlacementCoverage

