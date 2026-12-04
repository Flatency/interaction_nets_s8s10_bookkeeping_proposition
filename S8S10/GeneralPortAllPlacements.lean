import S8S10.GeneralPortChoices
import S8S10.GatePlacementReports
import S8S10.ReferenceCostAccounting
import S8S10.ReachablePortAgreement

namespace S8S10.PortOrigin.GeneralPortAllPlacements

open GroupedSelfLive (src closed nf)
open GatePlacementCoverage (core table cost entries finish)
open GeneralPortReference (meaning)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires)
open Schedule (Trace MaximalRun Unlabelled)
open FrontCopyFanHistory (compareRequests)
open ResidualRequestReadback (observation)



theorem agrees (A : Placement) :
    SourceAllowedRuns.AgreesFrom (refInit A src) (Fires (reader meaning) src) (RefFire compareRequests) :=
  (GatePlacementCoverage.all_choices_iff meaning A).mpr (choices A)

abbrev inputs : SourceDecisionView.Inputs := fun _ t => t = src

theorem represents : ReachableSourceReference.Represents (reader meaning) inputs compareRequests := by
  intro A t input fs z
  obtain rfl : t = src := input
  exact (SourceAllowedRuns.AgreesFrom.traces (agrees A) .nil).symm

/-- Any alternative port semantics can certify this same reference by
    checking just the reachable pairs across all placements of this input. -/
theorem alternative (R : SourceTableSemantics.Reader) :
    ReachableSourceReference.Represents R inputs compareRequests ↔ ReachablePortAgreement.Same (reader meaning) R inputs :=
  ReachablePortAgreement.exact_iff represents

theorem maximal (A : Placement) (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) (refInit A src) out) :
    ∃ z, out = some (cost A,z) ∧ Readback.graphRoot? (graphOf z.net) = some nf ∧
      (entries z).Perm (table (core A)) ∧ ∀ v, observation.denotes z v ↔ v = nf :=
  GatePlacementCoverage.report_maximal A (choices A) run

theorem interactions (A : Placement) (path : MaximalRun (Unlabelled (Fires (reader meaning) src)) (refInit A src) out) :
    ∃ k z, out = some (k,z) ∧ 24 ≤ k ∧ k ≤ 61 ∧
      (entries z).length = GatePlacementCoverage.fanCount (core A) ∧ (entries z).countP (fun e => !e.2) = 1 := by
  obtain ⟨z,terminal,_,perm,_⟩ := maximal A path
  have stats := GatePlacementCoverage.table_properties (core A)
  have range := (GatePlacementCoverage.extremes A).1
  exact ⟨cost A,z,terminal,range.1,range.2,perm.length_eq.trans stats.1,
    (List.Perm.countP_eq _ perm).trans stats.2.1⟩

/-- Every live pair on an admitted prefix has a source answer, even if it
    is scheduled earlier than on the representative native trace. -/
theorem input_sound (A : Placement) : EagerBodyCriterion.InputSound meaning A src observation :=
  GatePlacementCoverage.input_sound A (choices A)

/-- A conditional test for a physical BK on precisely this source; no
    global correctness assertion about the current report domain is needed.
    Only this input's native behaviour must agree with the chosen oracle. -/
theorem physical {B : Implementation L M} {obs : Observer L M} (A : Placement)
    (representation : SourceAllowedRuns.AgreesFrom (refInit A src) (Fires (reader meaning) src) (RefFire o))
    (sim : Refinement o B obs observation) (bound : CostBound o B F) :
    ∃ cs z, Trace (LiveFire B) cs (start B A src closed) z ∧ Schedule.Terminal (RunStep B) z ∧
      (∀ v, obs z.val v ↔ v = nf) ∧
      (∀ {out}, MaximalRun (RunStep B) (start B A src closed) out → out = some (cs.length,z)) ∧
      ∀ ds u, Trace (LiveFire B) ds (start B A src closed) u → Schedule.Terminal (RunStep B) u →
        cost A + ReferenceCostAccounting.managementSteps ds + managerCount (B.initial A src) + (ds.map Charge.managers).sum ≤
          F (compileRoot A src).nodes.length (cost A) := by
  obtain ⟨r,_,basis,stop,time,root,_⟩ := GatePlacementCoverage.witness A
  have native := (representation.traces .nil).mp ((SourceAllowedRuns.AgreesFrom.traces (agrees A) .nil).mpr basis)
  have end_ := (ref_terminal_iff o r).mpr ((ref_terminal_iff _ r).mp stop)
  obtain ⟨cs,z,path,done_,obs_,all_,budget⟩ := ReferenceCostAccounting.budget sim bound closed native end_
  refine ⟨cs,z,path,done_,fun v => (obs_ v).trans ?_,all_,?_⟩
  · change RetainedRoot.atRoot (graphOf r.net) _ v ↔ v = nf
    simp [RetainedRoot.atRoot,root,eq_comm]
  · simpa only [List.length_reverse,time] using budget

end S8S10.PortOrigin.GeneralPortAllPlacements
