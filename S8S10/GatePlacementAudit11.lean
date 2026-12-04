import S8S10.GatePlacementAudit10

namespace S8S10.PortOrigin.GatePlacementAudit

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Each closed check covers the eight choices of marks outside the three inner sites. -/
theorem checked110 : checked (true,true,false) = true := by decide +kernel
theorem checked111 : checked (true,true,true) = true := by decide +kernel

end S8S10.PortOrigin.GatePlacementAudit
