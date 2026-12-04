import S8S10.CompleteKeyHorizons
import S8S10.OneTraceReference

namespace S8S10.PortOrigin.CofinalLampingStandard

open CompleteKeyReference (Reports reader lift)
open CompleteKeyTraceCoverage (fan Checked)
open CompleteKeyDecisions (Selects)
open CompleteKeySpecification (Contract)
open CompleteKeyHorizons (stagesFor Pass ledger)
open OneTraceReference (Samples Stable HasHalt)
open ReachableSourceReference (closedInputs Determined ExpansionClosed)

def WithoutHaltChecks (D : Reports) : Prop := ∀ A t (ct : t.Closed),
  ¬ HasHalt D A t → Pass D A t (stagesFor D A ct)

/-- One halted source witness or all finite stages of one audit sequence.
    Source coverage includes a fan on a finite prefix of a divergent input,
    even if a different competing schedule postpones that fan indefinitely. -/
theorem reference (D : Reports) (obs : ReferenceObservation) :
    Contract D obs ↔ Samples D obs ∧ WithoutHaltChecks D ∧ Stable D obs ∧ ExpansionClosed (reader D) := by
  constructor
  · intro spec
    obtain ⟨sample,_,stable,expand⟩ := (OneTraceReference.contract_iff D obs).mp spec
    exact ⟨sample,fun A t ct _ => CompleteKeyHorizons.necessary spec.choices ct _,stable,expand⟩
  · rintro ⟨sample,checks,stable,expand⟩
    refine (OneTraceReference.contract_iff D obs).mpr ⟨sample,?_,stable,expand⟩
    intro site no
    exact ⟨_,CompleteKeyHorizons.at_source site.allowed (CompleteKeyHorizons.horizons D site.placement site.allowed)
      (checks _ _ site.allowed no) site.path site.live⟩

/-- Existence of a selected four-port report at every fan on these finite
    frames. The relation D supplies the source histories and their rows. -/
def Supported (D : Reports) (A : Placement) (t : Term) (fs : List Frame) : Prop :=
  ∀ k d, fan k d ∈ ledger A t fs → Selects D t (compileRoot A t) k d

theorem supported_iff (consistent : SourceTraceDecisions.Consistent D t (compileRoot A t)) :
    Supported D A t fs ↔ Checked D A t fs := by
  constructor
  · intro yes k d mem b
    exact ⟨fun other => consistent (yes k d mem) other,fun eq => eq ▸ yes k d mem⟩
  · intro ok k d mem
    exact (ok k d mem d).mpr rfl

/-- For confirmed reports no separate uniqueness proof is needed at the
    event. Validity of a confirmed ANN can itself require absence of
    off-diagonal bindings over all valid source histories. -/
theorem confirmed_choices (B : SourceReportSchedules.Reports) :
    let D := lift (PositiveReportSupport.confirmed B)
    Determined (reader D) closedInputs ↔
      ∀ A t (ct : t.Closed) n, Supported D A t (stagesFor D A ct n).frames := by
  dsimp only
  rw [CompleteKeyHorizons.determined_iff]
  apply forall_congr'; intro A; apply forall_congr'; intro t; apply forall_congr'; intro ct
  exact forall_congr' fun _ => (supported_iff (SourceTraceDecisions.lift_consistent
    (PositiveReportSupport.consistent B))).symm

/-- Whole reference acceptance for confirmed source reports with the
    lineage-aware root observation. Stage tests ask for a confirmed report;
    the inverse one-beta termination obligation is unchanged. -/
theorem lineage (B : SourceReportSchedules.Reports) :
    let D := lift (PositiveReportSupport.confirmed B)
    Contract D LineageRootObservation.observation ↔
      Samples D LineageRootObservation.observation ∧
        (∀ A t (ct : t.Closed), ¬ HasHalt D A t → ∀ n, Supported D A t (stagesFor D A ct n).frames) ∧
          ExpansionClosed (reader D) := by
  dsimp only
  rw [reference]
  let D := lift (PositiveReportSupport.confirmed B)
  have same : WithoutHaltChecks D ↔ ∀ A t (ct : t.Closed), ¬ HasHalt D A t →
      ∀ n, Supported D A t (stagesFor D A ct n).frames := by
    apply forall_congr'; intro A; apply forall_congr'; intro t; apply forall_congr'; intro ct
    apply forall_congr'; intro _
    exact forall_congr' fun _ => (supported_iff (SourceTraceDecisions.lift_consistent
      (PositiveReportSupport.consistent B))).symm
  exact ⟨fun ⟨s,w,_,e⟩ => ⟨s,same.mp w,e⟩,fun ⟨s,w,e⟩ => ⟨s,same.mpr w,OneTraceReference.lineage_stable,e⟩⟩

/-- Unfold the OLD raw report obligation inside a positive confirmed
    witness. Missing names cannot be silently accepted. A raw ANN still
    needs a universal exclusion of erased or later off-diagonal counterevidence
    insofar as the raw source reader records it. -/
theorem raw_event (B : SourceReportSchedules.Reports) (g : Net Tag) (k : CompleteMeetingKeys.Key) (d : Bool) :
    Selects (lift (PositiveReportSupport.confirmed B)) t g k d ↔
    ∃ old, CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph g) t g k = some old ∧
      PositiveReportSupport.Evidence B t g old d := by
  constructor
  · rintro ⟨xs,w,⟨old,id,h⟩,picked⟩
    exact ⟨old,id,PositiveReportSupport.selects_iff.mp ⟨xs,w,h,picked⟩⟩
  · rintro ⟨old,id,evidence⟩
    obtain ⟨xs,w,reported,picked⟩ := PositiveReportSupport.selects_iff.mpr evidence
    exact ⟨xs,w,⟨old,id,reported⟩,picked⟩

end S8S10.PortOrigin.CofinalLampingStandard
