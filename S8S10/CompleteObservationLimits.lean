import S8S10.OneTraceReference
import S8S10.MultiUseReadbackExample
import S8S10.HistoryObserverCounterexample

namespace S8S10.PortOrigin.CompleteObservationLimits

open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Halt Contract)
open Schedule (Trace Steps MaximalRun Unlabelled)
open SourceTableSemantics (Fires)
open MultiUseReadbackExample (source nf eager finish closed)

private abbrev plain : Oracle := fun _ _ _ => false

theorem raw : Trace (RefFire plain) finish.past.reverse (refInit eager source) finish := by
  obtain ⟨fs,trace,_⟩ := (MultiUseReadbackExample.run plain).labels
  suffices finish.past.reverse = fs from this.symm ▸ trace
  simp [FixedReference.past_of_trace trace,refInit]

private theorem fan_free_admitted (tr : Trace (RefFire o) fs r z)
    (none_ : ∀ f ∈ fs, f.action.pairing = none) :
    Trace (Fires (reader D) t) fs r z := by
  induction tr with
  | nil => exact .nil
  | cons edge tail ih =>
    refine .cons (SourceTableSemantics.of_justified edge ?_) (ih fun f mem => none_ f (List.mem_cons_of_mem _ mem))
    intro b bit
    rw [none_ _ List.mem_cons_self] at bit
    contradiction

/-- The reference source relation cannot disable this counterexample, even
    if it provides no report for any fan on any input. -/
theorem halt (D : Reports) : Halt D eager source finish.past.reverse finish :=
  ⟨fan_free_admitted raw (fun f mem => MultiUseReadbackExample.no_fan_fan f (List.mem_reverse.mp mem)),
    (ref_terminal_iff _ _).mp (MultiUseReadbackExample.stopped plain)⟩

theorem unambiguous (D : Reports) : SourceTraceDecisions.Unambiguous D eager source finish.past.reverse := by
  intro nm d mem
  obtain ⟨front,f,tail,r,s,split,pre,_,_,evt⟩ := TotalProducerPolicy.event_in_trace
    (g := compileRoot eager source) (base := CompleteKeySpecification.seed eager source) raw mem
  have ac := ((SourceTraceDecisions.event_iff (RefState.initialNet_of_steps pre.steps)).mp evt).1
  have inside : f ∈ finish.past.reverse := split ▸ List.mem_append_right _ List.mem_cons_self
  have none_ := MultiUseReadbackExample.no_fan_fan f (List.mem_reverse.mp inside)
  rw [ac] at none_
  contradiction

theorem no_lineage_read (v : Term) : ¬ LineageRootObservation.observation.denotes finish v := by
  rintro ⟨n,look⟩
  rw [MultiUseReadbackExample.old_keyed_fails] at look
  contradiction

set_option maxRecDepth 10000 in
theorem exclude (D : Reports) :
    ¬ Contract D bareReferenceObservation ∧ ¬ Contract D LineageRootObservation.observation ∧
      ¬ Contract D RetainedRoot.reference := by
  have absent : Readback.graphRoot? (graphOf finish.net) = none := by
    cases h : Readback.graphRoot? (graphOf finish.net) with
    | none => rfl
    | some v => exact (MultiUseReadbackExample.unreadable v ((Readback.graphRoot_spec _ _).mpr h)).elim
  refine ⟨fun spec => ?_,fun spec => ?_,fun spec => ?_⟩
  · obtain ⟨v,r,_⟩ := spec.sound closed (halt D)
    exact MultiUseReadbackExample.unreadable v r
  · obtain ⟨v,r,_⟩ := spec.sound closed (halt D)
    exact no_lineage_read v r
  · obtain ⟨v,r,_⟩ := spec.sound closed (halt D)
    change RetainedRoot.atRoot (graphOf finish.net) (LineageRootObservation.observation.denotes finish) v at r
    unfold RetainedRoot.atRoot at r
    rw [absent] at r
    exact no_lineage_read v r

/-- The source interval reader keeps both cuts of the three-use binder.
    All report-admitted schedules recover the right result at cost 18 on
    this example. The argument applies even when the supplied downstream
    key interpretation would fail after a future fan/fan interaction. -/
theorem interval_schedules (D : Reports) [DecidableEq K] (afterMeeting : RefState → Nat → Option K)
    (run : MaximalRun (Unlabelled (Fires (reader D) source)) (refInit eager source) out) :
    ∃ u, out = some (18,u) ∧ ∀ v, (IntervalRoot.reference afterMeeting).denotes u v ↔ source.NormalFormOf v := by
  obtain ⟨_,agree⟩ := SourceTraceDecisions.policy_free closed (halt D) (unambiguous D)
  exact MultiUseReadbackExample.every_reference afterMeeting _ ((SourceAllowedRuns.AgreesFrom.maximal agree).mp run)

theorem chronology (D : Reports) : ¬ OneTraceReference.Stable D HistoryObserverCounterexample.observer := by
  intro ok
  let run (b : Bool) := HistoryObserverCounterexample.arbitrary b (reader D) plain
  have halted (b : Bool) : Halt D HistoryObserverCounterexample.mixed HistoryObserverCounterexample.program
      (HistoryObserverCounterexample.frames b) (HistoryObserverCounterexample.last b) :=
    ⟨(run b).2.1,(ref_terminal_iff _ _).mp (run b).2.2⟩
  have sep := HistoryObserverCounterexample.separates
  exact sep.2.2.2.2 ((ok HistoryObserverCounterexample.closed (halted true) (halted false) sep.1 _).mp sep.2.2.1)

end S8S10.PortOrigin.CompleteObservationLimits
