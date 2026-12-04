import S8S10.SourcePlacementRecovery
import S8S10.SourceForkRequests
import S8S10.SoleFanAncestry
import S8S10.RetainedRoot

namespace S8S10.PortOrigin.SourceIntervalReadback

open SoleFanAncestry (ancestor separate Fan)
open SourceForkRequests (Request Truth fromOrigin)

/-- The locator is used only on live fans. All information in the recovered
    request consists of lexical source addresses. -/
def request? (r : RefState) (n : Nat) : Option Request := do
  guard (separate r.past)
  let i ← ancestor r.past n
  let fork ← SourcePlacementRecovery.fork? r i
  fromOrigin fork

/-- The lookup for each live fan succeeds, identifies its particular original
    fork, and recovers both ordered groups of uses of the source binder. -/
theorem request_of_steps (closed : t.Closed) (path : Schedule.Steps (RefStep o) k (refInit A t) r)
    (sep : separate r.past = true) (live : (n,tag) ∈ r.net.nodes) (fan : Fan tag) :
    ∃ i q, ancestor r.past n = some i ∧ SourceForkRequests.lookup A t i = some q ∧
      request? r n = some q ∧ Truth t q := by
  obtain ⟨i,anc,orig⟩ := SoleFanAncestry.origin_of_steps path sep live fan
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A t i).mpr orig)
  exact ⟨i,q,anc,found,by simpa [request?,sep,anc,SourcePlacementRecovery.fork_of_steps closed path,
    SourceForkRequests.lookup,guard] using found, SourceForkRequests.truth found⟩

abbrev Key := Source.Addr × Source.Addr

def key (q : Request) : Key := (q.owner,q.cut)

def atFuel (r : RefState) (fuel : Nat) : Option Term := do
  guard (separate r.past)
  LineageRootObservation.read r.net (fun n => (request? r n).map key) fuel ⟨[],fun _ => [],.pin 0⟩

private theorem mono (seen : atFuel r k = some v) (le : k ≤ m) : atFuel r m = some v := by
  obtain ⟨u,ok,body⟩ := Option.bind_eq_some_iff.mp seen
  exact Option.bind_eq_some_iff.mpr ⟨u,ok,LineageRootObservation.read_mono body le⟩

def observation : ReferenceObservation where
  denotes r v := ∃ k, atFuel r k = some v
  unique := by
    rintro r v w ⟨k,h⟩ ⟨m,j⟩
    exact Option.some.inj ((mono h (Nat.le_max_left k m)).symm.trans (mono j (Nat.le_max_right k m)))

theorem terminal_normal (closed : t.Closed) (path : Schedule.Steps (RefStep o) k (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) (seen : observation.denotes r v) : v.normal = true := by
  obtain ⟨_,eq⟩ := seen
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨phase⟩ := DemandPhase.reachable closed path
  exact KeyedTerminalNormal.normal_of_hot phase ((ref_terminal_iff o r).mp halt) phase.pin body

end S8S10.PortOrigin.SourceIntervalReadback
