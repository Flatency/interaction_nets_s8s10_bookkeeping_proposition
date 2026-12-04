import S8S10.LampingReadbackKeyCore

namespace S8S10.PortOrigin.NativeRetainedFanNames

open LampingReadbackConstruction (ForkKey fork)
open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)

/-- The record actually attached by the public terminal projection. -/
def record (r : RefState) (i : Nat) (a : Tag) : Option (Tree Name) :=
  r.source?.bind fun source => CompleteMeetingKeys.vertex source r i a

def key (r : RefState) (i : Nat) (a : Tag) : Option ForkKey :=
  ((record r i a).bind fork).map Prod.fst

/-- Exactly the key field sent to the component extractor for this node. -/
def labelKey (r : RefState) (i : Nat) (a : Tag) : Option ForkKey :=
  if LampingReadbackConstruction.nativeFan a then key r i a else none

end S8S10.PortOrigin.NativeRetainedFanNames
