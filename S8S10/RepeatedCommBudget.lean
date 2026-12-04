import S8S10.FrontCopyControls
import S8S10.FrontCopyFanRefinement
import S8S10.ReferenceCertificateExamples
import S8S10.FixedReference

namespace S8S10.PortOrigin.RepeatedCommBudget

open RepeatedTrace (placement initial)
open RepeatedSource (source)
open Schedule (Trace Steps Terminal)

private theorem closed : source.Closed :=
  (no_unresolved_iff_closed placement source).mp (by decide +kernel)

private def comm (a : Action) : Bool := a.pairing == some false

private def checked (result : Option (List Charge × Net GroupedRequestMachine.Node)) : Bool :=
  result.any fun (cs, h) =>
    h.wires.all PassiveGraph.passive && ((cs.filterMap Charge.commit).filter comm).length == 1

private def frontResult :=
  FrontCopyControls.follow 39 (GroupedRequestMachine.init placement source)

private def groupedResult :=
  GroupedThreeUseRuns.replay (GroupedRequestMachine.init placement source)
    ReferenceCertificateExamples.repeatedSites

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem front_checked : checked frontResult := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem grouped_checked : checked groupedResult := by decide +kernel

private theorem map_filter (fs : List Frame) :
    ((fs.map Frame.action).filter comm).length = (fs.filter fun f => comm f.action).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases h : comm f.action <;> simp [h, ih]

/-- A complete physical run bounds the number of matching labels on every
    native prefix, including prefixes driven by a different redex order. -/
private theorem bound {B : Implementation R M} {read : Observer R M} (sim : Refinement o B read obs)
    (physical : Trace (Fire B.toMachine) cs (graphOf (B.initial placement source)) target)
    (halt : Terminal (PhysStep B.toMachine) target)
    (one : ((cs.filterMap Charge.commit).filter comm).length = 1)
    (path : Steps (RefStep o) k initial r) :
    (r.past.filter fun f => f.action.pairing == some false).length ≤ 1 := by
  obtain ⟨final, eq, known⟩ := GroupedChurchCounterexample.lift_trace (B := B) physical
    (start B placement source closed) rfl
  have stopped : Terminal (RunStep B) final := by
    rintro next ⟨c, edge⟩
    exact halt next.val ⟨c, eq ▸ (edge : Fire B.toMachine final.val c next.val)⟩
  obtain ⟨fs, trace, _⟩ := path.labels
  obtain ⟨ds, _, replay, paid, _⟩ := sim.replayTrace trace (sim.initial placement source closed)
  obtain ⟨rest, _, perm⟩ :=
    Schedule.LabelDiamond.completePrefix (PhysicalSquare.labelDiamond B) known stopped replay
  have eqLen := ((perm.filterMap Charge.commit).filter comm).length_eq
  simp only [List.filterMap_append, List.filter_append, List.length_append, paid, one,
    map_filter] at eqLen
  have past : r.past = fs.reverse := by simpa [initial] using FixedReference.past_of_trace trace
  change (r.past.filter fun f => comm f.action).length ≤ 1
  rw [past, List.filter_reverse, List.length_reverse]
  omega

theorem front (path : Steps (RefStep FrontCopyFanHistory.compareRequests) k initial r) :
    (r.past.filter fun f => f.action.pairing == some false).length ≤ 1 := by
  obtain ⟨⟨cs, h⟩, hit, ok⟩ := (Option.any_eq_true ..).mp front_checked
  obtain ⟨passive, count⟩ := Bool.and_eq_true_iff.mp ok
  exact bound FrontCopyFanRefinement.refinement (FrontCopyControls.follow_sound hit)
    (PassiveGraph.terminal_of_passive _ _ passive) (beq_iff_eq.mp count) path

theorem grouped (path : Steps (RefStep ResidualRequests.compareRequests) k initial r) :
    (r.past.filter fun f => f.action.pairing == some false).length ≤ 1 := by
  obtain ⟨⟨cs, h⟩, hit, ok⟩ := (Option.any_eq_true ..).mp grouped_checked
  obtain ⟨passive, count⟩ := Bool.and_eq_true_iff.mp ok
  exact bound ResidualRequestReadback.refinement
    (GroupedThreeUseRuns.trace_physical (GroupedThreeUseRuns.replay_trace hit).1)
    (PassiveGraph.terminal_of_passive _ _ passive) (beq_iff_eq.mp count) path

end S8S10.PortOrigin.RepeatedCommBudget
