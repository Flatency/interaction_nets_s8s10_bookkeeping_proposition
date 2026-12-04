import S8S10.OmegaDynamicCoverage

namespace S8S10.PortOrigin.OmegaDynamicSpec

open Schedule (Steps)
open FrontCopyFanHistory (compareRequests)

def query (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe) (r : RefState) (p n : Nat) :=
  OmegaSocketSpec.query ann comm r p n <|> OmegaDynamicCoverage.query r p n

theorem registered (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (site : OmegaDynamicCoverage.locate r p n = some gen) :
    query ann comm r p n = some false ∧
    NestedSpreadReplay.Crosses r p n false (fun fallback u i j => (query ann comm u i j).getD (fallback u i j)) := by
  obtain ⟨_,_,source,physical⟩ := OmegaDynamicCoverage.observed ct pre site
  have hit : query ann comm r p n = some false := by
    cases prev : OmegaSocketSpec.query ann comm r p n with
    | none => simpa [query,prev] using source
    | some d => simp [query,prev,(OmegaSocketSpec.answer ct pre prev).2.symm.trans physical]
  exact ⟨hit,NestedSpreadReplay.cross_of_answer ct pre (OmegaDynamicCoverage.locate_iff.mp site).2.1 physical
    (fun _ => by simp [hit])⟩

/-- A source witness for a retained pair removes that pair from the pending
    oracle obligation, at any producer depth and after any reachable prefix. -/
def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    t ≠ NestedProjectionMeeting.source → ¬ LazyNormalSourceSpec.Known t →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    ThreeUseSourceCompletion.residual r p n = none → ForkChainMeeting.locate r p n = none →
    NestedSpreadRecognition.locate r p n = none → SpreadCopyMeeting.locate r p n = none →
    SpreadCopyCrossing.locate r p n = none → OmegaSocketCoverage.locate r p n = none →
    OmegaDynamicCoverage.locate r p n = none → (compareRequests r p n = true ↔ remaining r p n)

def extend (remaining : Paired) : Paired := fun r p n => OmegaDynamicCoverage.query r p n = some true ∨
  (OmegaDynamicCoverage.query r p n = none ∧ remaining r p n)

theorem outside_iff : OmegaSocketSpec.Outside (extend remaining) ↔
    Outside remaining := by
  constructor
  · intro h A t k r p n ct aff red old normal pre live a b c d e f g z miss
    simpa [extend,OmegaDynamicCoverage.query,miss] using h ct aff red old normal pre live a b c d e f g z
  · intro h A t k r p n ct aff red old normal pre live a b c d e f g z
    cases hit : OmegaDynamicCoverage.locate r p n with
    | none => simpa [extend,OmegaDynamicCoverage.query,hit] using h ct aff red old normal pre live a b c d e f g z hit
    | some gen =>
      obtain ⟨_,_,source,physical⟩ := OmegaDynamicCoverage.observed ct pre hit
      simp [extend,source,physical]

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
    | none => simp [NestedSpreadSpec.extendUsing,extend,query,h]
    | some d => cases d <;> simp [NestedSpreadSpec.extendUsing,query,h]
  exact same ▸ OmegaSocketSpec.reference_meets_iff ann comm provide (outside_iff.mpr outside)

private def advance (r : RefState) := (ReferenceDriver.next compareRequests r).getD r

private theorem next_advance (h : (ReferenceDriver.next compareRequests r).isSome = true) :
    ReferenceDriver.next compareRequests r = some (advance r) := by
  obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp h
  simp [advance,e]

/-- In the early schedule the lambda copy happens before the application
    spread. In the late schedule the two socket annihilations fire first. -/
def frontier (early : Bool) := if early then OmegaSocketBindings.frontier true
  else advance (advance (advance (OmegaSocketBindings.frontier false)))

theorem examples (early : Bool) :
    (∃ k, Steps (RefStep compareRequests) k (refInit (fun _ => true) ReferenceExamples.omega) (frontier early)) ∧
    OmegaDynamicCoverage.locate (frontier early) (if early then 18 else 20) 13 = some 1 := by
  constructor
  · cases early with
    | true => exact ⟨_,OmegaSocketBindings.reached true⟩
    | false =>
      let base := OmegaSocketBindings.frontier false
      have a := next_advance (r := base) (by decide +kernel)
      have b := next_advance (r := advance base) (by decide +kernel)
      have c := next_advance (r := advance (advance base)) (by decide +kernel)
      exact ⟨_,(((OmegaSocketBindings.reached false).snoc (ReferenceDriver.next_step a)).snoc
        (ReferenceDriver.next_step b)).snoc (ReferenceDriver.next_step c)⟩
  · cases early <;> decide +kernel

end S8S10.PortOrigin.OmegaDynamicSpec
