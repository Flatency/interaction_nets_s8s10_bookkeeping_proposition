import S8S10.GroupedReferenceProjection
import S8S10.GroupedRuleAvailability
import S8S10.ReachableNodeIds
import S8S10.CoreObservation

namespace S8S10.PortOrigin.GroupedRequestMachine

/-- The public observer sees precisely the erased native graph on every
    reachable representative, even before it has stopped. -/
theorem observes_erasure (s : Live implementation) {g : Net Node} (rep : graphOf g = s.val) :
    readsDecorated s.val v ↔ ReadsRoot (erase g) v := by
  constructor
  · intro seen
    have bare := readsDecorated.core seen
    rw [← rep] at bare
    change ReadsRoot (g.mapLabels Cell.coreTag) v at bare
    rw [(core_erase (ReachableNodeIds.live_representative s rep)).erase_core] at bare
    exact bare
  · intro root
    exact ⟨g,erase g,rep,core_erase (ReachableNodeIds.live_representative s rep),root⟩

private theorem clear_iff (g : Net Node) :
    NoActivePair nativeSignature (erase g) ↔ NoActivePair (cellSignature Record Empty) g := by
  constructor
  · intro no i j ca cb pair
    cases ca with
    | manager _ m => exact nomatch m
    | core a p =>
      cases cb with
      | manager _ m => exact nomatch m
      | core b n => exact no i j a b ⟨pair.1,List.mem_map.mpr ⟨_,pair.2.1,rfl⟩,
          List.mem_map.mpr ⟨_,pair.2.2.1,rfl⟩,pair.2.2.2⟩
  · intro no i j a b pair
    obtain ⟨p,n,enabled⟩ := GroupedReferenceProjection.lift_active pair
    exact no i j _ _ enabled

private theorem clear_rep {g h : Net Node} (same : graphOf g = graphOf h)
    (no : NoActivePair (cellSignature Record Empty) g) : NoActivePair (cellSignature Record Empty) h := by
  intro i j a b pair
  let existsPair := GraphHasActive (cellSignature Record Empty) (fun _ _ => True)
  have hp : existsPair (graphOf h) := ⟨i,j,a,b,pair,trivial⟩
  have gp : existsPair (graphOf g) := same.symm ▸ hp
  obtain ⟨i,j,a,b,active,_⟩ := gp
  exact no i j a b active

/-- A reference and its live grouped presentation stop together. Even
    when the two fan choices differ, neither choice can disable a redex. -/
theorem terminal_erasure (o : Oracle) (past : List Frame) (s : Live implementation) {g : Net Node}
    (rep : graphOf g = s.val) :
    Schedule.Terminal (RunStep implementation) s ↔ Schedule.Terminal (RefStep o) ⟨erase g,past⟩ := by
  rw [GroupedRuleAvailability.terminal_iff_no_pair,ref_terminal_iff,clear_iff]
  exact ⟨fun every => every g rep,fun clear raw eq => clear_rep (rep.trans eq.symm) clear⟩

end S8S10.PortOrigin.GroupedRequestMachine
