import S8S10.OpenCopyLocalResult
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.OpenPlacementResult

open Source (openSource)
open OpenTerminalChoice (intended)
open LastSplitDecision (policy)
open FrontCopyFanHistory (compareRequests)
open AffinePlacements (markings place)

theorem closed : openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

def finish (A : Placement) := ReferenceDriver.finish? compareRequests 40 (refInit A openSource)
def decisions (r : RefState) :=
  SourcePrefixReplay.accepts (fun s p n => some (LocalFanPatch.oracle policy s p n)) [] r.past.reverse
def result (r : RefState) := BinderNeighborSpec.verify r ReferenceCertificateExamples.openMoves 24 24

def checked (A : Placement) := (finish A).any fun r =>
  21 ≤ r.past.length && r.past.length ≤ 40 && decisions r && result r == some intended

end S8S10.PortOrigin.OpenPlacementResult
