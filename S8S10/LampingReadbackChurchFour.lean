import S8S10.LampingReadbackConstruction

namespace S8S10.PortOrigin.LampingReadbackConstruction.ChurchFour

open GroupedChurchCounterexample (eager source script four stopped)
open ResidualRequestAlignment (compareRequests)
open LampingPublicCriterion (retained)

private def replay (r : RefState) : List (Nat × Nat) → Option RefState
  | [] => some r
  | ij :: tail => do
    let m ← (First.moves r.net).find? (fun m => (m.i,m.j) == ij)
    replay (NativeCoverageTree.next compareRequests r m) tail

private theorem played (hit : replay r xs = some z) :
    Schedule.Steps (RefStep compareRequests) xs.length r z := by
  induction xs generalizing r with
  | nil => cases hit; exact .nil
  | cons ij xs ih =>
    obtain ⟨m,chosen,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact .cons ⟨_,NativeCoverageTree.next_fire (List.mem_of_find?_eq_some chosen)⟩ (ih rest)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def result := replay (refInit eager source) script
private theorem success : result.isSome := by decide +kernel
def endpoint : RefState := result.get success

/-- The recorded 25 interactions reach the very same native presentation as
the grouped physical run. One positive and two negative fans survive. -/
theorem native_endpoint :
    Schedule.Steps (RefStep compareRequests) 25 (refInit eager source) endpoint ∧
    Schedule.Terminal (RefStep compareRequests) endpoint ∧
    endpoint.net = GroupedRequestMachine.erase stopped ∧
    (endpoint.net.nodes.map Prod.snd).count .dupPos = 1 ∧
    (endpoint.net.nodes.map Prod.snd).count .dupNeg = 2 := by
  exact ⟨played (xs := script) (Option.some_get success).symm,
    (ReferenceCertificate.stopped_iff _ _).mp (by decide +kernel),by decide +kernel,
    by decide +kernel,by decide +kernel⟩

theorem read_four : retainedRead (retained endpoint) 110 = some (LampingProjection.encode four) := by
  decide +kernel

theorem certificate_four : (∀ v, ¬ ReadsRoot endpoint.net v) ∧
    AddressLampingPaths.Certificate source (query (retained endpoint) 110) := by
  refine ⟨fun v => ?_,certificate GroupedChurchCounterexample.closed GroupedChurchCounterexample.normalizes read_four⟩
  rw [native_endpoint.2.2.1]
  exact GroupedChurchCounterexample.unreadable v

end S8S10.PortOrigin.LampingReadbackConstruction.ChurchFour
