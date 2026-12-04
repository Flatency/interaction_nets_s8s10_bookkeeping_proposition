import S8S10.GeneralPortAuditData
import S8S10.GatePlacementTable

namespace S8S10.PortOrigin.GeneralPortAuditFinite

open GroupedSelfLive (src)
open GatePlacementCoverage (table core)
open GeneralPortAuditData (check)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite : (AffinePlacements.markings src).all (fun m =>
    let A := AffinePlacements.place m
    check A (table (core A))) = true := by decide +kernel

end S8S10.PortOrigin.GeneralPortAuditFinite
