import S8S10.Readback

/-! The existing bounded physical component discovery can be used
without importing the public readback aggregation. -/
namespace S8S10.PortOrigin.LampingReadbackConstruction

abbrev Wiring := Endpoint → Option Endpoint

def nodeOf : Endpoint → Option Nat
  | .port n _ => some n
  | .pin _ => none

/-- First unseen neighbour in physical slot order. Each new node is
numbered by its discovery from pin zero, independently of its native ID. -/
def nextNode (wire : Wiring) (seen : List Nat) : Option Nat :=
  seen.findSome? fun n => [0,1,2].findSome? fun slot => do
    let other ← (wire (.port n slot)).bind nodeOf
    if other ∈ seen then none else some other

def discover (wire : Wiring) : Nat → List Nat → List Nat
  | 0,seen => seen
  | k+1,seen => match nextNode wire seen with
    | some n => discover wire k (seen ++ [n])
    | none => seen

end S8S10.PortOrigin.LampingReadbackConstruction

namespace S8S10.PortOrigin.RootComponentProjection
open LampingReadbackConstruction
/-- Native names in the very order used to build the public reader's rows. -/
def names (g : Net Tag) :=
  discover (Readback.mate g) g.nodes.length (((Readback.mate g (.pin 0)).bind nodeOf).toList)

end S8S10.PortOrigin.RootComponentProjection
