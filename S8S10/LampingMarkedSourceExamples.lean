import S8S10.LampingTableAgreement
import S8S10.LampingSourceTableCoverage
import S8S10.ReachableSourceReference

namespace S8S10.PortOrigin.OpenMarkedSourceReference

open Source (openSource)
open FrontCopyFanHistory (compareRequests)
open LampingResidualCutReader (combined)
open LampingSourceTableReader (withCommonCut)
open SourceTableSemantics (Justifies)
open OpenPlacementResult (finish closed)
open ReachableSourceReference (Represents Determined)
open Schedule (Steps)

private def checked (A : Placement) := (finish A).any fun z =>
  LampingContactAudit.checkTraceWith (LampingTableAgreement.lookup openSource 6) z.past.reverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem placements : (AffinePlacements.markings openSource).all (fun m => checked (AffinePlacements.place m)) = true := by
  decide +kernel

theorem exact_at (pre : Steps (RefStep compareRequests) k (refInit A openSource) r)
    (live : HistoryOracle.LiveFan r p n) :
    Justifies combined openSource r p n b ↔ compareRequests r p n = b := by
  obtain ⟨m,mem,same⟩ := AffinePlacements.covers openSource A
  have initial : refInit (AffinePlacements.place m) openSource = refInit A openSource := congrArg (fun g => RefState.mk g []) same
  have driver : finish (AffinePlacements.place m) = finish A := congrArg (ReferenceDriver.finish? compareRequests 40) initial
  obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
  have run := LocalTerminalDriver.frames found
  have pass := List.all_eq_true.mp placements m mem
  simp only [checked,driver,found,Option.any_some] at pass
  obtain ⟨pair,named,verdict⟩ := LampingContactAudit.all_live closed run (ReferenceDriver.sound found).2 pass pre live
  constructor
  · exact fun why => (LampingTableAgreement.of_lookup closed named verdict why).symm
  · intro bit
    obtain ⟨moves,rows,read,pick⟩ := LampingSourceTableCoverage.open_evidence pre live
    exact ⟨moves,rows,.inl read,bit ▸ pick⟩

abbrev inputs : SourceDecisionView.Inputs := fun _ t => t = openSource

/-- The two original readers and the extension by residual cuts give
    exactly the same full schedules on all 32 effective annotations.
    The existence half comes from the old reader alone. -/
theorem represents : Represents combined inputs compareRequests ∧ Represents withCommonCut inputs compareRequests := by
  constructor <;> apply ReachableSourceReference.represents_of_native <;> rintro A t k r p n rfl pre live b
  · exact exact_at pre live
  · constructor
    · rintro ⟨moves,rows,read,sel⟩
      exact (exact_at pre live).mp ⟨moves,rows,.inl read,sel⟩
    · rintro rfl
      exact LampingSourceTableCoverage.open_evidence pre live

theorem determined : Determined combined inputs ∧ Determined withCommonCut inputs := by
  have accepted : ∀ {A t}, inputs A t → t.Closed := fun eq => eq ▸ closed
  exact ⟨(ReachableSourceReference.exists_iff accepted).mp ⟨_,represents.1⟩,
    (ReachableSourceReference.exists_iff accepted).mp ⟨_,represents.2⟩⟩

end S8S10.PortOrigin.OpenMarkedSourceReference

namespace S8S10.PortOrigin.RepeatedMarkedSourceReference

open FrontCopyFanHistory (compareRequests)
open LampingResidualCutReader (combined)
open RepeatedSource (source)
open RepeatedCoverageFrontier (closed)
open RepeatedAllScheduleContacts (producer)
open ReachableSourceReference (Represents)
open SourceTableSemantics (Justifies)

private abbrev graph := LampingContactPrefixes.Repeated.graph

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cuts : (List.finRange 6).all (fun i =>
    LampingTableAgreement.cutsAgree source graph (producer i) (decide (i ≠ 0)) 7) = true := by decide +kernel

theorem exact_at (pre : Schedule.Steps (RefStep compareRequests) k RepeatedTrace.initial r)
    (live : HistoryOracle.LiveFan r p n) : Justifies combined source r p n b ↔ compareRequests r p n = b := by
  have old := LampingSourceTableCoverage.repeated (d := b) pre live
  constructor
  · intro why
    obtain ⟨i,named,found⟩ := RepeatedAllScheduleContacts.live_class pre live
    have bit := RepeatedAllScheduleContacts.decision pre live found
    have base : r.initialNet = graph := RefState.initialNet_of_steps pre
    have members : ∀ j : Fin 6, j ∈ List.finRange 6 := by decide
    have checked := List.all_eq_true.mp cuts i (members i)
    have only := LampingTableAgreement.of_cuts closed named (fuel := 7) (d := decide (i ≠ 0))
      (base ▸ checked) (fun h => (old.mp h).trans bit) why
    exact bit.trans only.symm
  · intro bit
    obtain ⟨moves,rows,read,sel⟩ := old.mpr bit.symm
    exact ⟨moves,rows,.inl (.inl read),sel⟩

theorem represents : Represents combined (fun A t => A = RepeatedTrace.placement ∧ t = source) compareRequests := by
  apply ReachableSourceReference.represents_of_native
  rintro A t k r p n ⟨rfl,rfl⟩ pre live b
  exact exact_at pre live

end S8S10.PortOrigin.RepeatedMarkedSourceReference
