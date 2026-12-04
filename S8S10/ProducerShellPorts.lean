import S8S10.CompletePortLamping
import S8S10.SocketRowHistory

namespace S8S10.PortOrigin.ProducerShellPorts

open Development (Mark Marked)
open Source (Addr)
open CompletePortLamping (Arm PortMap)
open CompleteMeetingKeys (Key legacy)
open LambdaSocketRows (Sockets shells)
open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)

def fromTree (t : Term) (g : Net Tag) (positive : Bool) (tree : Tree Name) : Option (Branches Mark) := do
  let native ← legacy (SourcePlacementRecovery.fromGraph g) t g tree
  SocketRowHistory.front g native (if positive then 0 else 1)

/-- A positive front carries the binder port of the copied lambda; a negative
    front carries its body. Keep every surviving shell matching this ticket. -/
def arm (t : Term) (s : Marked) (positive : Bool) (ticket : Mark) : Arm :=
  let candidates := (shells s t ticket []).map Prod.fst
  if candidates.isEmpty then none
  else if positive then some fun _ a => candidates.contains a
  else some fun v _ => candidates.any fun p => (p ++ [Branch.body]).isPrefixOf v

def map : PortMap := fun t g positive tree _ s branch => do
  let tickets ← fromTree t g positive tree
  arm t s positive (tickets.get branch)

def interpreted (t : Term) (s : Marked) (tickets : Sockets) : CompletePortLamping.Ports :=
  ⟨fun i => arm t s true (tickets.positive.get i), fun j => arm t s false (tickets.negative.get j)⟩

theorem tickets_at (old : CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph g) t g k = some prior)
    (found : SocketRowHistory.fromKey g prior = some tickets) :
    fromTree t g true k.1 = some tickets.positive ∧ fromTree t g false k.2 = some tickets.negative := by
  obtain ⟨p,hp,next⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨n,hn,last⟩ := Option.bind_eq_some_iff.mp next
  cases last
  obtain ⟨pos,left,next⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨neg,right,last⟩ := Option.bind_eq_some_iff.mp next
  cases last
  simp [fromTree,hp,hn,left,right]

theorem ports (pos : fromTree t g true k.1 = some tickets.positive)
    (neg : fromTree t g false k.2 = some tickets.negative) :
    CompletePortLamping.ports map t g k xs s = interpreted t s tickets := by
  unfold CompletePortLamping.ports interpreted
  congr 1 <;> funext i <;> simp [map,pos,neg]

end S8S10.PortOrigin.ProducerShellPorts
