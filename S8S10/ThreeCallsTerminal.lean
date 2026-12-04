import S8S10.ThreeCallsIncidence
import S8S10.NativeDriverBound
import S8S10.CoreObservation

namespace S8S10.PortOrigin.ThreeCallsTerminal

open Schedule (Steps MaximalRun Terminal)
open ThreeCallsIncidence (term identity closed place)
open FrontCopyFanHistory (compareRequests)

def finish (A : Placement) := ReferenceDriver.finish? compareRequests 80 (refInit A term)
def profile (A : Placement) := (finish A).map fun r => (r.past.length, Readback.graphRoot? (graphOf r.net))
def check (A : Placement) := (profile A).any fun (k,v) => 25 ≤ k && k ≤ 80 && v == some identity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : (AffinePlacements.markings term).all (fun m => check (AffinePlacements.place m)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem extremes : profile (place true) = some (25,some identity) ∧ profile allLAPP = some (80,some identity) := by
  decide +kernel

theorem driver (A : Placement) : ∃ z, finish A = some z ∧ 25 ≤ z.past.length ∧ z.past.length ≤ 80 ∧
    Readback.graphRoot? (graphOf z.net) = some identity := by
  obtain ⟨m,mem,base⟩ := AffinePlacements.covers term A
  have ok := List.all_eq_true.mp checked m mem
  have same := congrArg (fun g => ReferenceDriver.finish? compareRequests 80 (RefState.mk g [])) base
  change finish (AffinePlacements.place m) = finish A at same
  unfold check profile at ok
  rw [same] at ok
  cases hit : finish A with
  | none => simp [hit] at ok
  | some z =>
    simp only [hit,Option.map_some,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    exact ⟨_,rfl,ok.1.1,ok.1.2,ok.2⟩

/-- The reference state remembers the order of the frames. Its erased
    terminal graph, up to port-preserving presentation, does not. -/
theorem terminal_graphs {t : Term} (ct : t.Closed)
    (path : Steps (RefStep compareRequests) k (refInit A t) r) (stop : Terminal (RefStep compareRequests) r)
    (other : Steps (RefStep compareRequests) m (refInit A t) z) (last : Terminal (RefStep compareRequests) z) :
    graphOf r.net = graphOf z.net := by
  let sim := FrontCopyFanRefinement.refinement
  have initial := sim.initial A t ct
  obtain ⟨g,left,lr⟩ := sim.replay_length FrontCopyMachine.commit_visible initial path
  obtain ⟨h,right,rr⟩ := sim.replay_length FrontCopyMachine.commit_visible initial other
  have gh := ((Schedule.randomDescent sim.diamond right (sim.coupled_halt FrontCopyMachine.commit_visible rr last)).1
    left (sim.coupled_halt FrontCopyMachine.commit_visible lr stop)).1
  have decorated := lr.1.2.trans ((congrArg Subtype.val gh).trans rr.1.2.symm)
  have eq := congrArg (Graph.mapLabels GroupedRequestMachine.eraseTag) decorated
  change graphOf (GroupedRequestMachine.erase (FrontCopyReplay.decode r)) =
    graphOf (GroupedRequestMachine.erase (FrontCopyReplay.decode z)) at eq
  simpa only [FrontCopyReplay.decode,GroupedRequestMachine.erase_decorate] using eq

/-- All schedules of this specified reference are covered, on every
    marking. This asserts no source support for its later fan decisions. -/
theorem maximal (A : Placement) : ∃ k, 25 ≤ k ∧ k ≤ 80 ∧ profile A = some (k,some identity) ∧
    ∀ {out}, MaximalRun (RefStep compareRequests) (refInit A term) out →
      ∃ r, out = some (k,r) ∧ Readback.graphRoot? (graphOf r.net) = some identity ∧
        ∀ v, Readback.graphRoot? (graphOf r.net) = some v ↔ LampingProjection.LampingResult term v := by
  obtain ⟨z,hit,lo,hi,read⟩ := driver A
  obtain ⟨k,_,pre,all⟩ := NativeDriverBound.maximal_length closed hit
  obtain ⟨fs,tr,len⟩ := pre.labels
  have number : z.past.length = k := by simp [FixedReference.past_of_trace tr,refInit,len]
  refine ⟨k,number ▸ lo,number ▸ hi,by simp [profile,hit,number,read],?_⟩
  intro out schedule
  obtain ⟨r,rfl⟩ := all schedule
  cases schedule with
  | finite other halted =>
    have eq := terminal_graphs closed other halted pre (ReferenceDriver.sound hit).2
    refine ⟨r,rfl,eq ▸ read,?_⟩
    intro v
    rw [eq,read,LampingProjection.lampingResult_iff closed,Option.some.injEq]
    exact ⟨fun h => h ▸ ThreeCallsIncidence.normal,fun nf => ThreeCallsIncidence.normal.unique nf⟩

end S8S10.PortOrigin.ThreeCallsTerminal
