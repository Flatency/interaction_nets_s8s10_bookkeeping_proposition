import S8S10.GatePlacementAudit

namespace S8S10.PortOrigin.GatePlacementAudit

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Each closed check covers the eight choices of marks outside the three inner sites. -/
theorem checked000 : checked (false,false,false) = true := by decide +kernel
theorem checked001 : checked (false,false,true) = true := by decide +kernel

end S8S10.PortOrigin.GatePlacementAudit
