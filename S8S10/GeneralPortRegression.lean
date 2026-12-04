import S8S10.GeneralPortReference
import S8S10.GeneralPortSnapshots

namespace S8S10.PortOrigin.GeneralPortRegression

open GroupedSelfLive (src nf)
open SourceReportSchedules (Selects reader)
open GeneralPortReference (raw extra meaning preserve)
open GeneralPortSnapshots (clear no_cross)
open SourceTableSemantics (Fires Justifies)
open Schedule (MaximalRun Unlabelled)
open ResidualRequestReadback (observation)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem frozen_choices : FrozenSevenContacts.Choices meaning := by
  intro s
  apply preserve ((SparseReferenceSchedules.frozen_choices s _).mpr rfl)
  intro _
  apply no_cross
  cases s with
  | first => decide +kernel
  | window z => cases z <;> decide +kernel
  | missing i => cases i <;> decide +kernel

theorem eager_choices : EagerBodyCriterion.Choices meaning :=
  ⟨preserve ((SparseReferenceSchedules.eager_choices.1 _).mpr rfl) (fun e => Bool.noConfusion e),
   preserve ((SparseReferenceSchedules.eager_choices.2 _).mpr rfl) (fun _ => no_cross (by decide +kernel))⟩

theorem mixed_choices : GroupedResidualCertificate.Choices meaning :=
  ⟨preserve ((SparseReferenceSchedules.mixed_choices.1 _).mpr rfl) (fun e => Bool.noConfusion e),
   fun i => preserve ((SparseReferenceSchedules.mixed_choices.2 i _).mpr rfl) (fun _ => no_cross (by cases i <;> decide +kernel))⟩

theorem frozen (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedConservativeAudit.seed out) :
    ∃ u, out = some (61,u) ∧ graphOf u.net = graphOf (GroupedConservativeAudit.atStep 61).net ∧
      Readback.graphRoot? (graphOf u.net) = some nf ∧ ∀ v, observation.denotes u v ↔ LampingProjection.LampingResult src v :=
  FrozenSevenContacts.maximal frozen_choices run

theorem eager (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedEagerResidualGap.seed out) :
    ∃ u, out = some (24,u) ∧ ∀ v, observation.denotes u v ↔ v = nf := EagerBodyCriterion.maximal eager_choices run

theorem mixed (run : MaximalRun (Unlabelled (Fires (reader meaning) src)) GroupedSelfConsequences.seed out) :
    ∃ u, out = some (37,u) ∧ Readback.graphRoot? (graphOf u.net) = some nf ∧ ∀ v, observation.denotes u v ↔ v = nf :=
  GroupedResidualCertificate.maximal mixed_choices run

theorem open_choice : Selects meaning Source.openSource PortOrigin.Trace.openStart.net BinaryCopyExamples.openKey d ↔ d = false :=
  preserve (SparseCallBindings.open_choice.mpr rfl) (fun h => Bool.noConfusion h) d

theorem repeated_choice (c : Bool) :
    Selects meaning RepeatedSource.source RepeatedTrace.initial.net (BinaryCopyExamples.repKey c) d ↔ d = true :=
  preserve ((SparseCallBindings.repeated_choice c).mpr rfl) (fun _ => no_cross (by cases c <;> decide +kernel)) d

theorem open_first (pre : Schedule.Steps (RefStep o) k PortOrigin.Trace.openStart r) (first : PortOrigin.Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Justifies (reader meaning) Source.openSource r p n d ↔ d = false := by
  obtain ⟨_,base,_,⟨_,id,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have key : ProducerBindingTransport.key r p n = some BinaryCopyExamples.openKey := id.trans (canonical.symm.trans (Option.some_get _).symm)
  rw [SharedInputGraphSpec.named _ key,base]; exact open_choice

theorem repeated_site (c : Bool) (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : RepeatedAllScheduleContacts.classify r p n = some (if c then 4 else 5)) :
    Justifies (reader meaning) RepeatedSource.source r p n d ↔ d = true := by
  have key : ProducerBindingTransport.key r p n = some (BinaryCopyExamples.repKey c) :=
    (RepeatedAllScheduleContacts.classify_iff (i := if c then 4 else 5)).mp named
  rw [SharedInputGraphSpec.named _ key,RefState.initialNet_of_steps pre]; exact repeated_choice c

/-- Read each body-to-body return directly with the recursive decoder, on
    the single marked checkpoint after the four gates were opened. Each
    diagonal retains exactly the variable of the indicated inner copy. -/
def bodyReturn (g : Net Tag) (k : ProducerBindingTransport.Key) (side : Bool) : Bool :=
  (PortHistoryDecoder.decode g k).any fun q =>
    match q with
    | .cross (.start (.body _)) b (.body _) => b == side &&
      [false,true].all fun i => [false,true].all fun j =>
        (GeneralPortSnapshots.atState src GroupedResidualSource.snapshot q).visible i j ==
          some (if i = j then [(GroupedResidualSource.captured b i,GroupedResidualSource.rowTicket i)] else [])
    | _ => false

theorem eager_body : bodyReturn GroupedEagerResidualGap.g GroupedEagerResidualGap.producer false = true := by decide +kernel

theorem mixed_body (b : Bool) : bodyReturn GroupedSelfConsequences.seed.net (GroupedSelfBlocked.pair b) b = true := by
  cases b <;> decide +kernel

end S8S10.PortOrigin.GeneralPortRegression
