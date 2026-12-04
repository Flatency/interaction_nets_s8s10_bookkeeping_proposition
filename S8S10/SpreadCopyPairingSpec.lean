import S8S10.SpreadCopyHistorySpec
import S8S10.SpreadCopyRectangleHistory

namespace S8S10.PortOrigin.SpreadCopyPairingSpec

open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)

def query (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe) (r : RefState) (p n : Nat) :=
  SpreadCopyDevelopment.queryWith ann r p n <|> SpreadCopyCrossing.queryWith comm r p n

/-- The negative endpoint was either born as a body front or still carries
    its original lexical-fork origin. Its history cannot return both. -/
theorem exclusive (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (body : SpreadCopyMeeting.locate r p n = some m) (fork : SpreadCopyCrossing.locate r p n = some c) : False := by
  have x := (SpreadCopyMeeting.located ct pre body).2.1
  have y := (SpreadCopyCrossing.located ct pre fork).2.1
  cases x.symm.trans y

theorem query_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    query ann comm r p n = some d ↔
      (d = true ∧ (SpreadCopyMeeting.locate r p n).isSome) ∨ (d = false ∧ (SpreadCopyCrossing.locate r p n).isSome) := by
  rw [query,SpreadCopyDevelopment.query_agrees ct pre,SpreadCopyCrossing.query_agrees ct pre]
  cases a : SpreadCopyMeeting.locate r p n with
  | none =>
    cases c : SpreadCopyCrossing.locate r p n with
    | none => simp [SpreadCopyMeeting.query,a,SpreadCopyCrossing.query,c]
    | some m => cases d <;> simp [SpreadCopyMeeting.query,a,SpreadCopyCrossing.answer ct pre c]
  | some m =>
    cases c : SpreadCopyCrossing.locate r p n with
    | none => cases d <;> simp [SpreadCopyMeeting.answer ct pre a]
    | some _ => exact (exclusive ct pre a c).elim

theorem cross_query (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (found : query ann comm r p n = some d) :
    NestedSpreadReplay.Crosses r p n d (fun fallback s i j => (query ann comm s i j).getD (fallback s i j)) := by
  apply NestedSpreadReplay.cross_of_answer ct pre
  · rcases (query_iff ct pre).mp found with ⟨_,hit⟩ | ⟨_,hit⟩
    · obtain ⟨m,site⟩ := Option.isSome_iff_exists.mp hit
      exact (SpreadCopyMeeting.located ct pre site).2.2.2.1
    · obtain ⟨m,site⟩ := Option.isSome_iff_exists.mp hit
      exact (SpreadCopyCrossing.located ct pre site).2.2.2.2.1
  · rcases (query_iff ct pre).mp found with ⟨rfl,hit⟩ | ⟨rfl,hit⟩
    · obtain ⟨_,site⟩ := Option.isSome_iff_exists.mp hit
      exact SpreadCopyMeeting.candidate ct pre site
    · obtain ⟨_,site⟩ := Option.isSome_iff_exists.mp hit
      exact SpreadCopyCrossing.candidate ct pre site
  · simp [found]

/-- Delegate an unresolved crossing to the remainder only if its source
    observation is absent. A negative answer is the COMM decision. -/
def extend (choose : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe) (remaining : Paired) : Paired := fun r p n =>
  SpreadCopyCrossing.queryWith choose r p n = some true ∨
    (SpreadCopyCrossing.queryWith choose r p n = none ∧ remaining r p n)

def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    t ≠ NestedProjectionMeeting.source → ¬ LazyNormalSourceSpec.Known t →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    ThreeUseSourceCompletion.residual r p n = none → ForkChainMeeting.locate r p n = none →
    NestedSpreadRecognition.locate r p n = none → SpreadCopyMeeting.locate r p n = none →
    SpreadCopyCrossing.locate r p n = none → (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff : NestedSpreadSpec.Outside (extend choose remaining) ↔ Outside remaining := by
  constructor
  · intro h A t k r p n ct aff red old normal pre live a b c d e f miss
    simpa [extend,SpreadCopyCrossing.queryWith,miss] using (h ct aff red old normal pre live a b c d e f)
  · intro h A t k r p n ct aff red old normal pre live a b c d e f
    cases site : SpreadCopyCrossing.locate r p n with
    | none => simpa [extend,SpreadCopyCrossing.queryWith,site] using (h ct aff red old normal pre live a b c d e f site)
    | some m =>
      simp [extend,SpreadCopyCrossing.query_agrees ct pre choose,SpreadCopyCrossing.answer ct pre site,
        SpreadCopyCrossing.candidate ct pre site]

theorem reference_meets_iff (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (outside : Outside remaining) :
    let paired := NestedSpreadSpec.extendUsing (query ann comm) remaining
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (NestedProjectionSpec.extend paired)))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  have same : NestedSpreadSpec.extendUsing (query ann comm) remaining =
      NestedSpreadSpec.extendUsing (SpreadCopyDevelopment.queryWith ann) (extend comm remaining) := by
    funext r p n
    cases h : SpreadCopyDevelopment.queryWith ann r p n with
    | none => simp [NestedSpreadSpec.extendUsing,extend,query,h]
    | some d => cases d <;> simp [NestedSpreadSpec.extendUsing,query,h]
  exact same ▸ SpreadCopyDevelopment.reference_meets_iff ann provide (outside_iff.mpr outside)

end S8S10.PortOrigin.SpreadCopyPairingSpec
