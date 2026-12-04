import S8S10.DynamicBinderMeeting
import S8S10.OmegaSocketSpec

namespace S8S10.PortOrigin.DynamicBinderSpec

open Schedule (Steps)
open FrontCopyFanHistory (compareRequests)

/-- Existence ranges over finite legal developments, even on a diverging
    input. This proof-side domain does not require exhaustive search to
    terminate on a miss. A proposed script can be checked executably. -/
def Covered (r : RefState) (p n : Nat) : Prop :=
  ∃ moves bit, DynamicBinderMeeting.query r p n moves = some bit

theorem covered_iff (input : r.source? = some t) :
    Covered r p n ↔ ∃ moves, DynamicBinderMeeting.Evidence t r p n moves := by
  constructor
  · rintro ⟨m,_,hit⟩
    exact ⟨m,((DynamicBinderMeeting.query_iff input).mp hit).1⟩
  · rintro ⟨m,e⟩
    exact ⟨m,false,(DynamicBinderMeeting.query_iff input).mpr ⟨e,rfl⟩⟩

theorem agreement (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (h : Covered r p n) :
    HistoryOracle.LiveFan r p n ∧ compareRequests r p n = false := by
  obtain ⟨_,d,s,site,legal,vis⟩ := (covered_iff (RefState.source_of_steps ct pre)).mp h
  exact ⟨site.live,(DynamicBinderMeeting.physical ct pre site legal vis).2⟩

noncomputable def support (r : RefState) (p n : Nat) : Option Bool :=
  open Classical in if Covered r p n then some false else none

noncomputable def query (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe) (r : RefState) (p n : Nat) :=
  OmegaSocketSpec.query ann comm r p n <|> support r p n

theorem registered (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (h : Covered r p n) : query ann comm r p n = some false ∧
    NestedSpreadReplay.Crosses r p n false (fun fallback u a b => (query ann comm u a b).getD (fallback u a b)) := by
  obtain ⟨live,phys⟩ := agreement ct pre h
  have hit : query ann comm r p n = some false := by
    cases old : OmegaSocketSpec.query ann comm r p n with
    | none => simp [query,old,support,h]
    | some d => simp [query,old,(OmegaSocketSpec.answer ct pre old).2.symm.trans phys]
  exact ⟨hit,NestedSpreadReplay.cross_of_answer ct pre live phys (fun _ => by simp [hit])⟩

def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    t ≠ NestedProjectionMeeting.source → ¬ LazyNormalSourceSpec.Known t →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    ThreeUseSourceCompletion.residual r p n = none → ForkChainMeeting.locate r p n = none →
    NestedSpreadRecognition.locate r p n = none → SpreadCopyMeeting.locate r p n = none →
    SpreadCopyCrossing.locate r p n = none → OmegaSocketCoverage.locate r p n = none →
    ¬ Covered r p n → (compareRequests r p n = true ↔ remaining r p n)

def extend (remaining : Paired) : Paired := fun r p n => ¬ Covered r p n ∧ remaining r p n

theorem outside_iff : OmegaSocketSpec.Outside (extend remaining) ↔ Outside remaining := by
  constructor
  · intro h A t k r p n ct aff red old normal pre live a b c d e f g z miss
    simpa [extend,miss] using h ct aff red old normal pre live a b c d e f g z
  · intro h A t k r p n ct aff red old normal pre live a b c d e f g z
    by_cases site : Covered r p n
    · simp [extend,site,(agreement ct pre site).2]
    · simpa [extend,site] using h ct aff red old normal pre live a b c d e f g z site

theorem reference_meets_iff (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (outside : Outside remaining) :
    let paired := NestedSpreadSpec.extendUsing (query ann comm) remaining
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (NestedProjectionSpec.extend paired)))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  have same : NestedSpreadSpec.extendUsing (query ann comm) remaining =
      NestedSpreadSpec.extendUsing (OmegaSocketSpec.query ann comm) (extend remaining) := by
    funext r p n
    cases h : OmegaSocketSpec.query ann comm r p n with
    | none => by_cases site : Covered r p n <;> simp [NestedSpreadSpec.extendUsing,extend,query,support,h,site]
    | some d => cases d <;> simp [NestedSpreadSpec.extendUsing,query,h]
  exact same ▸ OmegaSocketSpec.reference_meets_iff ann comm provide (outside_iff.mpr outside)

end S8S10.PortOrigin.DynamicBinderSpec
