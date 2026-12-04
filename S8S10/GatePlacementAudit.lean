import S8S10.GatePlacementTable

namespace S8S10.PortOrigin.GatePlacementAudit

open GroupedSelfLive (src nf)
open GatePlacementCoverage (core table entries finish cost Core)

def check (A : Placement) : Bool := (finish A).any fun z =>
  (z.past.length == cost A) && (Readback.graphRoot? (graphOf z.net) == some nf) &&
    decide ((entries z).Perm (table (core A)))

def masks (c : Core) := (AffinePlacements.markings src).filter (fun m => core (AffinePlacements.place m) == c)

def checked (c : Core) := (masks c).all (fun m => check (AffinePlacements.place m))

theorem from_classes (ok : ∀ c, checked c = true) :
    (AffinePlacements.markings src).all (fun m => check (AffinePlacements.place m)) = true := by
  apply List.all_eq_true.mpr
  intro m mem
  apply List.all_eq_true.mp (ok (core (AffinePlacements.place m))) m
  simp [masks,mem]

end S8S10.PortOrigin.GatePlacementAudit

