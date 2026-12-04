import S8S10.SourcePlacementRecovery
import S8S10.SourceForkRequests

namespace S8S10.PortOrigin.FrontCopySeed

open GroupedRequestMachine (Record)

/-- Read the lexical fork from the source binder and its use intervals.
    Read syntax locations from the original graph's demand port. -/
def seed (r : RefState) (n : Nat) (a : Tag) : Record :=
  if a = .dupNeg then
    ((SourcePlacementRecovery.fork? r n).bind SourceForkRequests.fromOrigin).map
      fun q => .fork (SourceForkRequests.toPhysical q)
  else do
    let t ← r.source?
    let labels := Lineage.inputLabels ⟨t,.port 0 0,r.initialNet,[]⟩
    let .syntax m ← labels.lookup n | none
    return .syntax (.source m.origin)

theorem seed_congr (same : r.initialNet = s.initialNet) : seed r = seed s := by
  funext n a
  simp only [seed,SourcePlacementRecovery.fork?,SourcePlacementRecovery.placement,RefState.source?,same]

/-- This includes syntax labels as well as forks, and covers lookups for
    absent nodes and every native tag. -/
theorem seed_eq (initEq : r.initialNet = compileRoot A t) (closed : t.Closed) :
    seed r = GroupedRequestMachine.seed A t := by
  have pre : Schedule.Steps (RefStep (fun _ _ _ => false)) 0 (refInit A t) (refInit A t) := .nil
  rw [seed_congr (s := refInit A t) initEq]
  funext n a
  by_cases fan : a = .dupNeg
  · simp only [seed,GroupedRequestMachine.seed,fan,if_true,SourcePlacementRecovery.fork_of_steps closed pre,
      SourceForkRequests.physical_request,SourceForkRequests.lookup,Option.map_map,Function.comp_def]
  · simp only [seed,GroupedRequestMachine.seed,fan,if_false,RefState.source_of_steps closed pre]
    rfl

theorem seed_of_steps (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    seed r = GroupedRequestMachine.seed A t :=
  seed_eq (RefState.initialNet_of_steps pre) closed

end S8S10.PortOrigin.FrontCopySeed
