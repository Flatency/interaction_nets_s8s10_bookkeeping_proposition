import S8S10.GateBaseWindows
import S8S10.GatePlacementTable

namespace S8S10.PortOrigin.GateBaseFrontier

open GroupedSelfLive (src)
open GatePlacementCoverage (table core)
open GateBaseWindows (sites)
open SourceReportSchedules (Selects)

set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem first_three (body gate : Bool) : (table (false,body,gate)).take 3 = sites body := by
  cases body <;> cases gate <;> decide +kernel

/-- At every native entry for which the port-history reader has no plan,
    one birth or one of the two initial diagonal cuts gives the source
    evidence. The port-history profile identifies these prefix entries. -/
theorem selected (A : Placement) (mem : (some k,d) ∈ (table (core A)).take (if (core A).1 then 0 else 3)) :
    Selects SparseReferenceSchedules.meaning src (compileRoot A src) k d := by
  cases frozen : A [.arg,.body] with
  | false =>
    apply GateBaseWindows.selected A frozen
    simpa only [core,frozen,Bool.false_eq_true,if_false,first_three] using mem
  | true =>
    simp [core,frozen] at mem

end S8S10.PortOrigin.GateBaseFrontier


