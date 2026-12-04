import S8S10.CompiledSiteNames
import S8S10.TotalProducerHistory
import S8S10.SourcePlacementRecovery

namespace S8S10.PortOrigin.CompleteMeetingKeys

open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open SourcePlacementRecovery (placement)

abbrev Key := Tree Name × Tree Name

/-- Leaves are source syntax positions, binder-tree routes, erasers or the
    distinguished root. Descendants use the earlier action and its output
    slot. Neither a runtime identifier nor the current pairing is in a key. -/
def vertex (t : Term) (r : RefState) := TotalProducerHistory.extract (CompiledSiteNames.seed (placement r) t) r.initialNet r.past

def key (t : Term) (r : RefState) (p n : Nat) : Option Key := do
  return (← vertex t r p .dupPos, ← vertex t r n .dupNeg)

end S8S10.PortOrigin.CompleteMeetingKeys
