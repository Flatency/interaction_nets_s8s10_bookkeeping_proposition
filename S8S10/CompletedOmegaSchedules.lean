import S8S10.FinitePortCompletion
import S8S10.ProducerOmegaCofinal

namespace S8S10.PortOrigin.CompletedOmegaSchedules

open Schedule (Steps Trace MaximalRun Unlabelled InfiniteRun)
open OmegaAuditedOrigins (seed)
open ReferenceExamples (omega)
open FrontCopyFanHistory (compareRequests)
open CompleteKeyReference (reader)
open FinitePortCompletion (reports)
open SourceTableSemantics (Fires Justifies)

/-- A single report relation can extend the finite grouped example and
    preserve every decision throughout the infinite self-application. -/
theorem waiting (pre : Steps (RefStep compareRequests) j seed r) (live : HistoryOracle.LiveFan r p n) :
    Justifies (reader reports) omega r p n b ↔ b = compareRequests r p n := by
  have old := ProducerOmegaCofinal.waiting pre live
  have ct : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Scoped,Term.Closed]
  exact (FinitePortCompletion.at_waiting ct ((old _).mpr rfl)).trans (old b)

theorem agreement : SourceAllowedRuns.AgreesFrom seed (Fires (reader reports) omega) (RefFire compareRequests) := by
  intro k r pre f u
  constructor
  · rintro ⟨⟨_,edge⟩,just⟩
    exact SourcePrefixReplay.switch_step edge fun b bit =>
      ((waiting pre (SourcePrefixReplay.fan_active edge bit)).mp (just b bit)).symm
  · intro edge
    exact SourceTableSemantics.of_justified edge fun b bit =>
      (waiting pre (SourcePrefixReplay.fan_active edge bit)).mpr (SourceTableReference.recorded edge bit).symm

theorem all_schedules :
    Trace (Fires (reader reports) omega) fs seed u ↔ Trace (RefFire compareRequests) fs seed u :=
  agreement.traces .nil

theorem all_maximal_diverge :
    InfiniteRun (Unlabelled (Fires (reader reports) omega)) seed ∧
      ∀ {out}, MaximalRun (Unlabelled (Fires (reader reports) omega)) seed out → out = none := by
  obtain ⟨inf,all_⟩ := FrontCopyOmegaLoop.reference_all_diverge
  have run := agreement.maximal.mpr (Schedule.MaximalRun.infinite inf)
  cases run with
  | infinite path => exact ⟨path,fun sched => all_ (agreement.maximal.mp sched)⟩

end S8S10.PortOrigin.CompletedOmegaSchedules
