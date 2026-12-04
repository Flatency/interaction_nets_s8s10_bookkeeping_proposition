import S8S10.NestedSpreadTable
import S8S10.LazyNormalSourceSpec
import S8S10.SpreadCopyMeeting

namespace S8S10.PortOrigin.NestedSpreadSpec

open Schedule (Steps)
open FrontCopyFanHistory (compareRequests)
open NestedSpreadRecognition (locate)
open NestedSpreadTable (query)

/-- A classified encounter uses only the marked source cells recovered
    from its producers. Delegate other encounters to the remaining pairing. -/
def extendUsing (copied : RefState → Nat → Nat → Option Bool) (remaining : Paired) : Paired := fun r p n =>
  query r p n = some true ∨ (query r p n = none ∧
    (copied r p n = some true ∨ (copied r p n = none ∧ remaining r p n)))

abbrev extend := extendUsing SpreadCopyMeeting.query

def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    t ≠ NestedProjectionMeeting.source → ¬ LazyNormalSourceSpec.Known t →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    ThreeUseSourceCompletion.residual r p n = none → ForkChainMeeting.locate r p n = none →
    locate r p n = none → SpreadCopyMeeting.locate r p n = none →
    (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff_using
    (agree : ∀ {A t k r p n}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
      copied r p n = SpreadCopyMeeting.query r p n) :
    LazyNormalSourceSpec.Outside (extendUsing copied remaining) ↔ Outside remaining := by
  constructor
  · intro h A t k r p n ct aff red old norm pre live reg identity residual chain miss copyMiss
    simpa [extendUsing,agree ct pre,query,miss,SpreadCopyMeeting.query,copyMiss] using h ct aff red old norm pre live reg identity residual chain
  · intro h A t k r p n ct aff red old norm pre live reg identity residual chain
    cases site : locate r p n with
    | none =>
      cases copied : SpreadCopyMeeting.locate r p n with
      | none =>
        simpa [extendUsing,agree ct pre,query,site,SpreadCopyMeeting.query,copied] using (h ct aff red old norm pre live reg identity residual chain site copied)
      | some _ => simp [extendUsing,agree ct pre,query,site,SpreadCopyMeeting.answer ct pre copied,SpreadCopyMeeting.candidate ct pre copied]
    | some m =>
      simp [extendUsing,NestedSpreadTable.answer ct pre site,(NestedSpreadTable.physical ct pre site).2.1]

theorem outside_iff : LazyNormalSourceSpec.Outside (extend remaining) ↔ Outside remaining :=
  outside_iff_using (fun _ _ => rfl)

theorem reference_meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : Outside remaining) :
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend (extend remaining)))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (NestedProjectionSpec.extend (extend remaining))))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ LazyNormalSourceSpec.Remaining :=
  LazyNormalSourceSpec.reference_meets_iff provide (outside_iff.mpr outside)

end S8S10.PortOrigin.NestedSpreadSpec
