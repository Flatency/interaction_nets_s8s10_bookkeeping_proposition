import S8S10.FiniteHistoryOracle
import S8S10.RepeatedCrossSchedule
import S8S10.RepeatedRecognitionWitness

namespace S8S10.PortOrigin.HistoryOracle

/-- Preserving all physical inputs to a rule preserves the entire frame and
    its endpoint, including the appended history used by later decisions. -/
private theorem same_fire (old : RefFire o r f u) (atSite : o r f.positiveId f.negativeId =
    other r f.positiveId f.negativeId) : RefFire other r f u := by
  cases old with
  | @fire p n a b rhs live selected =>
    change o r p n = other r p n at atSite
    have frame : frameOf o r p n a b = frameOf other r p n a b := by simp [frameOf, atSite]
    rw [frame]
    exact .fire live (atSite ▸ selected)

private abbrev fallback := Lineage.oracle RepeatedMeetings.input

/-- On the repeated input, fill uncovered sites using its earlier row oracle.
    At covered sites the local source observation gives the same physical step. -/
theorem repeated_agrees (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) (p n : Nat) :
    extend fallback r p n = fallback r p n := by
  cases hit : query r p n with
  | none => simp [extend,hit]
  | some c =>
    obtain ⟨s,known,obs,keep⟩ := (query_iff pre).mp hit
    cases s with
    | repeated i =>
      have ann := RepeatedEveryPrefix.answer_ann pre known.2
      rw [query_at_repeated pre known.2] at hit
      cases hit
      simp [extend, query_at_repeated pre known.2, fallback, Lineage.oracle, ann]
    | openCut =>
      obtain ⟨_,_,openPre⟩ := known.1
      exact False.elim (RefState.open_repeated_disjoint openPre pre rfl)
    | binderCross =>
      have comm := RepeatedBinderPorts.old_answer known.2.2
      have found := query_at_binder pre known.2.1 known.2.2
      simp [extend, found, fallback, Lineage.oracle, comm]
    | outerIdentity =>
      have ann := RepeatedIdentityPorts.old_answer pre known.2.2
      simp [extend, query_at_identity pre known.2.1 known.2.2, fallback, Lineage.oracle, ann]
    | useGrid j =>
      have ann := RepeatedGridPorts.old_answer known.2.2
      simp [extend, query_at_grid pre known.2.1 known.2.2, fallback, Lineage.oracle, ann]

private theorem replay_from (tail : Schedule.Steps (RefStep fallback) d r u)
    (pre : Schedule.Steps (RefStep fallback) k RepeatedTrace.initial r) :
    Schedule.Steps (RefStep (extend fallback)) d r u := by
  induction tail generalizing k with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨f, step⟩ := edge
    exact .cons ⟨f, same_fire step (repeated_agrees pre _ _).symm⟩ (ih (pre.snoc ⟨f,step⟩))

theorem replay_repeated (pre : Schedule.Steps (RefStep fallback) k RepeatedTrace.initial r) :
    Schedule.Steps (RefStep (extend fallback)) k RepeatedTrace.initial r :=
  replay_from pre .nil

/-- Both original allocation orders can proceed through either exposed
    dynamic call. The last action is chosen by the new finite-source query. -/
theorem repeated_fires (alt i : Bool) :
    let r := (RepeatedMeetings.endpoint alt).ref
    let p := RepeatedMeetings.pos alt i
    let n := RepeatedMeetings.neg alt i
    ∃ f u, RefFire (extend fallback) r f u ∧ f.action.pairing = some true ∧
      SupportedChoice r p n true ∧ Schedule.Steps (RefStep (extend fallback)) 24 RepeatedTrace.initial u ∧
      f.positiveId = p ∧ f.negativeId = n := by
  dsimp only
  have pre := replay_repeated (RepeatedMeetings.reachable alt)
  have pair := RepeatedRecognition.original_exposes alt i
  exact fire_of_query pre pair.1 (query_at_repeated pre pair)

/-- The open cut can take its sixth step for every fallback oracle. -/
theorem open_fires (other : Oracle) : ∃ f u,
    RefFire (extend other) Trace.openMeet f u ∧ f.action.pairing = some false ∧
    SupportedChoice Trace.openMeet 18 23 false ∧
    Schedule.Steps (RefStep (extend other)) 6 Trace.openStart u ∧
    f.positiveId = 18 ∧ f.negativeId = 23 := by
  have pre := Trace.open_reachable (extend other)
  exact fire_of_query pre Trace.open_active (query_at_open pre Trace.open_no_earlier Trace.open_active)

/-- Two independently exposed redexes at the same instant require different
    native patches. The queries are keyed by causal history, not addresses. -/
theorem simultaneous_answers :
    query RepeatedTrace.canonical 28 15 = some false ∧
    query RepeatedTrace.canonical 32 33 = some true ∧
    query RepeatedTrace.alternate 32 15 = some false ∧
    query RepeatedTrace.alternate 28 29 = some true := by decide +kernel

end S8S10.PortOrigin.HistoryOracle
