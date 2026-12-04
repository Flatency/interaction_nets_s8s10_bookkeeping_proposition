import S8S10.OmegaSocketCoverage

namespace S8S10.PortOrigin.OmegaSocketSpec

open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)

def query (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe) (r : RefState) (p n : Nat) :=
  SpreadCopyPairingSpec.query ann comm r p n <|> OmegaSocketCoverage.query r p n

def extend (remaining : Paired) : Paired := fun r p n =>
  OmegaSocketCoverage.query r p n = some true ∨ (OmegaSocketCoverage.query r p n = none ∧ remaining r p n)

private theorem earlier (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (old : SpreadCopyPairingSpec.query ann comm r p n = some d) : HistoryOracle.LiveFan r p n ∧ compareRequests r p n = d := by
  rcases (SpreadCopyPairingSpec.query_iff ct pre).mp old with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨_,s⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(SpreadCopyMeeting.located ct pre s).2.2.2.1,SpreadCopyMeeting.candidate ct pre s⟩
  · obtain ⟨_,s⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(SpreadCopyCrossing.located ct pre s).2.2.2.2.1,SpreadCopyCrossing.candidate ct pre s⟩

theorem answer (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : query ann comm r p n = some d) : HistoryOracle.LiveFan r p n ∧ compareRequests r p n = d := by
  cases old : SpreadCopyPairingSpec.query ann comm r p n with
  | some bit =>
    obtain rfl : bit = d := by simpa [query,old] using hit
    exact earlier ct pre old
  | none =>
    have found : OmegaSocketCoverage.query r p n = some d := by simpa [query,old] using hit
    cases site : OmegaSocketCoverage.locate r p n with
    | none => simp [OmegaSocketCoverage.query,site] at found
    | some s =>
      obtain ⟨_,arg,actual⟩ := OmegaSocketCoverage.observed ct pre site
      exact ⟨(OmegaSocketCoverage.located site).2.1,actual.trans (Option.some.inj (arg.symm.trans found))⟩

theorem cross_query (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (hit : query ann comm r p n = some d) :
    NestedSpreadReplay.Crosses r p n d (fun fallback x a b => (query ann comm x a b).getD (fallback x a b)) := by
  obtain ⟨live,bit⟩ := answer ct pre hit
  exact NestedSpreadReplay.cross_of_answer ct pre live bit (fun _ => by simp [hit])

/-- Before the crossing even other fan/fan choices may intervene. The
    public reference lookup still finds this same site, then replays every
    fan-free suffix with the recorded charges and the same readback. -/
theorem delayed (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (site : OmegaSocketCoverage.locate r p n = some s) (later : Schedule.Trace (RefFire compareRequests) fs r u)
    (skipPair : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n)) :
    query ann comm u p n = some true ∧
    NestedSpreadReplay.Crosses u p n true (fun fallback x a b => (query ann comm x a b).getD (fallback x a b)) := by
  obtain ⟨_,before,_⟩ := pre.labels
  have path := (before.append later).steps
  have retained := OmegaSocketCoverage.stays site later skipPair (reference_compiled_wellFormed ct pre)
  obtain ⟨_,source,candidate⟩ := OmegaSocketCoverage.observed ct path retained
  have hit : query ann comm u p n = some true := by
    cases old : SpreadCopyPairingSpec.query ann comm u p n with
    | none => simp [query,old,source]
    | some d => simp [query,old,(earlier ct path old).2.symm.trans candidate]
  exact ⟨hit,cross_query ct path hit⟩

def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    t ≠ NestedProjectionMeeting.source → ¬ LazyNormalSourceSpec.Known t →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    ThreeUseSourceCompletion.residual r p n = none → ForkChainMeeting.locate r p n = none →
    NestedSpreadRecognition.locate r p n = none → SpreadCopyMeeting.locate r p n = none →
    SpreadCopyCrossing.locate r p n = none → OmegaSocketCoverage.locate r p n = none →
    (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff : SpreadCopyPairingSpec.Outside (extend remaining) ↔ Outside remaining := by
  constructor
  · intro h A t k r p n ct aff red old normal pre live a b c d e f g miss
    simpa [extend,OmegaSocketCoverage.query,miss] using h ct aff red old normal pre live a b c d e f g
  · intro h A t k r p n ct aff red old normal pre live a b c d e f g
    cases site : OmegaSocketCoverage.locate r p n with
    | none => simpa [extend,OmegaSocketCoverage.query,site] using h ct aff red old normal pre live a b c d e f g site
    | some s =>
      obtain ⟨_,source,candidate⟩ := OmegaSocketCoverage.observed ct pre site
      simp [extend,source,candidate]

/-- The covered causal shapes discharge whole classes of arbitrary native
    prefixes. The terminal and conservative-translation obligations retain
    their previous statements. -/
theorem reference_meets_iff (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (outside : Outside remaining) :
    let paired := NestedSpreadSpec.extendUsing (query ann comm) remaining
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (NestedProjectionSpec.extend paired)))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  have same : NestedSpreadSpec.extendUsing (query ann comm) remaining =
      NestedSpreadSpec.extendUsing (SpreadCopyPairingSpec.query ann comm) (extend remaining) := by
    funext r p n
    cases h : SpreadCopyPairingSpec.query ann comm r p n with
    | none => simp [NestedSpreadSpec.extendUsing,extend,query,h]
    | some d => cases d <;> simp [NestedSpreadSpec.extendUsing,query,h]
  exact same ▸ SpreadCopyPairingSpec.reference_meets_iff ann comm provide (outside_iff.mpr outside)

/-- Both orders genuinely enlarge the previously covered domain. -/
theorem filled (s : OmegaSocketBindings.Site) (e : Bool) :
    let r := OmegaSocketBindings.frontier e
    let p := (s.nodes e).1
    let n := (s.nodes e).2
    SpreadCopyPairingSpec.query ann comm r p n = none ∧ query ann comm r p n = some true ∧
      NestedSpreadReplay.Crosses r p n true (fun fallback x a b => (query ann comm x a b).getD (fallback x a b)) := by
  dsimp only
  have ct : ReferenceExamples.omega.Closed := by
    simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  have pre := OmegaSocketBindings.reached e
  have miss : SpreadCopyPairingSpec.query ann comm (OmegaSocketBindings.frontier e) (s.nodes e).1 (s.nodes e).2 = none := by
    rw [SpreadCopyPairingSpec.query,SpreadCopyDevelopment.query_agrees ct pre,SpreadCopyCrossing.query_agrees ct pre]
    cases s <;> cases e <;> decide +kernel
  have answer := (OmegaSocketCoverage.observed ct pre (OmegaSocketCoverage.examples s e)).2.1
  have hit : query ann comm (OmegaSocketBindings.frontier e) (s.nodes e).1 (s.nodes e).2 = some true := by
    simpa [query,miss] using answer
  exact ⟨miss,hit,cross_query ct pre hit⟩

/-- After the two ANN steps and one more lambda copy the next pair has
    causal trees on both sides, but still lacks a binding certificate. -/
theorem next_gap :
    ∃ r, Steps (RefStep compareRequests) 3 (OmegaSocketBindings.frontier false) r ∧
      ((r.past.take 3).reverse.map Frame.action) =
        [actionOf .dupPos .dupNeg true,actionOf .dupPos .dupNeg true,actionOf .lam .dupNeg false] ∧
      HistoryOracle.LiveFan r 20 13 ∧ (SocketCausality.atNode r 20 .dupPos).isSome = true ∧
      (SocketCausality.atNode r 13 .dupNeg).isSome = true ∧
      ForkChainSpec.query HistoryOracle.witness r 20 13 = none ∧ NestedSpreadTable.query r 20 13 = none ∧
      SpreadCopyMeeting.query r 20 13 = none ∧ SpreadCopyCrossing.query r 20 13 = none ∧
      OmegaSocketCoverage.locate r 20 13 = none := by
  let a := (ReferenceDriver.next compareRequests (OmegaSocketBindings.frontier false)).get (by decide +kernel)
  let b := (ReferenceDriver.next compareRequests a).get (by decide +kernel)
  let r := (ReferenceDriver.next compareRequests b).get (by decide +kernel)
  have e₁ : ReferenceDriver.next compareRequests (OmegaSocketBindings.frontier false) = some a := (Option.some_get _).symm
  have e₂ : ReferenceDriver.next compareRequests a = some b := (Option.some_get _).symm
  have e₃ : ReferenceDriver.next compareRequests b = some r := (Option.some_get _).symm
  refine ⟨r,.cons (ReferenceDriver.next_step e₁) (.cons (ReferenceDriver.next_step e₂)
    (.cons (ReferenceDriver.next_step e₃) .nil)),?_⟩
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

end S8S10.PortOrigin.OmegaSocketSpec
