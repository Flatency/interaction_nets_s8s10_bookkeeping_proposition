import S8S10.RepeatedGridReplay

namespace S8S10.PortOrigin.SourceOracleCompletion

open HistoryOracle (Site locate SupportedChoice)
open Schedule (Steps)

/-- A completion supplies the source relation only where the finite history
    probes do not identify the pair. It has no physical machine argument. -/
def meaning (remaining : Paired) : Paired := fun r p n =>
  if (locate r p n).isSome then SupportedChoice r p n true else remaining r p n

/-- Oracle answers are free on the reference side. The unclassified relation
    need not have an executable decision procedure. -/
noncomputable def oracle (provide : (s : Site) → HistoryOracle.Observation s) (remaining : Paired) : Oracle :=
  open Classical in RepeatedGridReplay.withSource provide (fun r p n => decide (remaining r p n))

/-- The specification of a source query also applies to a history generated
    by another oracle, before the two executions have been related. -/
theorem at_pair (provide : (s : Site) → HistoryOracle.Observation s) (remaining : Paired)
    (pre : Steps (RefStep o) k (refInit A t) r) :
    oracle provide remaining r p n = true ↔ meaning remaining r p n := by
  classical
  cases found : locate r p n with
  | none => simp [oracle,RepeatedGridReplay.withSource,HistoryOracle.queryWith,found,meaning]
  | some s =>
    have known := (HistoryOracle.locate_iff pre).mp found
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp ((HistoryOracle.domain_iff pre).mpr ⟨s,known⟩)
    have pick := (HistoryOracle.queryWith_iff provide pre).mpr ((HistoryOracle.query_iff pre).mp hd)
    simp only [oracle,RepeatedGridReplay.withSource,pick,Option.getD_some,meaning,found,
      Option.isSome_some,if_true]
    rw [← HistoryOracle.query_iff pre,hd,Option.some.injEq]

theorem answers (provide : (s : Site) → HistoryOracle.Observation s) (remaining : Paired) :
    Answers (meaning remaining) (oracle provide remaining) :=
  fun _ pre _ => at_pair provide remaining pre

def Outside (remaining : Paired) (o : Oracle) : Prop :=
  ∀ {A t k r p n}, t.Closed → Steps (RefStep o) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → locate r p n = none → (o r p n = true ↔ remaining r p n)

theorem candidate_answers (c : GridOrigin.Machine) :
    Answers (meaning remaining) c.oracle ↔ Outside remaining c.oracle := by
  constructor
  · intro allPairs A t k r p n closed pre live missing
    simpa [meaning,missing] using allPairs closed pre live
  · intro outside r p n A t k closed pre live
    cases found : locate r p n with
    | none => simpa [meaning,found] using outside closed pre live found
    | some s =>
      have hit := (HistoryOracle.query_iff pre).mpr
        (RepeatedGridReplay.supported c pre ((HistoryOracle.locate_iff pre).mp found))
      simp only [meaning,found,Option.isSome_some,if_true,← HistoryOracle.query_iff pre,hit,Option.some.injEq]

/-- On the recognized domain the candidate agreement is a theorem; outside
    it, realizing the independent source relation is exactly what is needed
    to replay every active fan choice. -/
theorem agreement_iff (c : GridOrigin.Machine) (provide : (s : Site) → HistoryOracle.Observation s) :
    OracleTransport.AgreeOnRuns c.oracle (oracle provide remaining) ↔ Outside remaining c.oracle := by
  rw [← candidate_answers c]
  constructor
  · intro agree r p n A t k closed pre live
    rw [agree closed pre p n live]
    exact at_pair provide remaining pre
  · intro ans A t r k closed pre p n live
    have eq := (ans closed pre live).trans (at_pair provide remaining pre).symm
    cases h : c.oracle r p n <;> cases h' : oracle provide remaining r p n <;> simp_all

/-- The hypothesis about unregistered encounters is necessary and sufficient
    for the *candidate's* fan answers. Once supplied, full specification
    transport preserves the cost function, the observer and the interpretation. -/
theorem meets_iff (c : GridOrigin.Machine) (provide : (s : Site) → HistoryOracle.Observation s)
    (outside : Outside remaining c.oracle)
    {R M : Type} {B : Implementation R M} {I : Interpretation R M} {read : Observer R M} {F : Cost.Bound} :
    MeetsSpec (meaning remaining) (oracle provide remaining) B I read F obs ↔
      MeetsSpec (meaning remaining) c.oracle B I read F obs :=
  (OracleTransport.AgreeOnRuns.meets_iff ((agreement_iff c provide).mpr outside)).symm

end S8S10.PortOrigin.SourceOracleCompletion
