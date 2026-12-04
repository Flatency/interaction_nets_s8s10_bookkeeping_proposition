import S8S10.OracleSpecTransport
import S8S10.RepeatedExposedCalls
import S8S10.OpenGroupedFirstChoice
import S8S10.RepeatedBinderCandidates

namespace S8S10.PortOrigin.SourceChoiceReplay

open HistoryOracle (Site Located locate query queryWith SupportedChoice)
open ResidualRequests (compareRequests)
open GroupedRequestMachine (init erase)
open GroupedReferenceProjection (Framed)
open Schedule (Steps Trace)

def covered : Site → Bool
  | .repeated _ | .outerIdentity | .openCut | .binderCross => true
  | .useGrid _ => false

/-- Choose from the four lexical cells where the candidate has been
    verified. Outside that domain the fallback remains explicit. -/
def extend (provide : (s : Site) → HistoryOracle.Observation s) (fallback : Oracle) : Oracle := fun r p n =>
  match locate r p n with
  | some s => if covered s then (BindingChoice.select ((provide s).probe r p n)).getD (fallback r p n)
              else fallback r p n
  | none => fallback r p n

private theorem closed : RepeatedSource.source.Closed :=
  (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)

private theorem query_at (known : Located s r p n) (domain : covered s = true) :
    query r p n = some (compareRequests r p n) := by
  obtain ⟨⟨_,_,pre⟩,exposed⟩ := known
  cases s with
  | repeated i =>
    rw [SiblingRequests.candidate_ann (A := RepeatedTrace.placement) closed pre exposed.1
      (SiblingRequests.of_birthKey exposed.2)]
    exact HistoryOracle.query_at_repeated pre exposed
  | outerIdentity =>
    rw [SiblingRequests.candidate_ann (A := RepeatedTrace.placement) closed pre exposed.1
      (SiblingRequests.of_birthKey exposed.2)]
    exact HistoryOracle.query_at_identity pre exposed.1 exposed.2
  | openCut =>
    rw [OpenGroupedFirstChoice.candidate_comm pre exposed.2 exposed.1]
    exact HistoryOracle.query_at_open pre exposed.2 exposed.1
  | binderCross =>
    rw [(RepeatedBinderCandidates.comm pre exposed.1 exposed.2).2]
    exact HistoryOracle.query_at_binder pre exposed.1 exposed.2
  | useGrid _ => contradiction

/-- The same comparison bit satisfies the independently defined source
    binding relation, for every reachable occurrence in the covered domain. -/
theorem preserves (known : Located s r p n) (domain : covered s = true) :
    SupportedChoice r p n d ↔ compareRequests r p n = d := by
  have hit := query_at known domain
  obtain ⟨o,k,path⟩ := known.1
  have equiv : query r p n = some d ↔ SupportedChoice r p n d := by
    cases s <;> exact HistoryOracle.query_iff path
  rw [← equiv,hit,Option.some.injEq]

/-- The fallback cannot affect a classified occurrence. Arbitrary legal
    source developments can be supplied independently for each site. -/
theorem at_covered (known : Located s r p n) (domain : covered s = true)
    (provide : (s : Site) → HistoryOracle.Observation s) (fallback : Oracle) :
    extend provide fallback r p n = compareRequests r p n := by
  obtain ⟨o,k,path⟩ := known.1
  have supports := (preserves known domain).mpr rfl
  have selected : queryWith provide r p n = some (compareRequests r p n) := by
    cases s <;> exact (HistoryOracle.queryWith_iff provide path).mpr supports
  simpa [extend,known.recognized,domain,HistoryOracle.queryWith] using
    congrArg (fun v : Option Bool => v.getD (fallback r p n)) selected

def AgreesOnCovered (candidate : Oracle) : Prop :=
  ∀ {s r p n}, Located s r p n → covered s = true → candidate r p n = compareRequests r p n

theorem agrees_with (provide : (s : Site) → HistoryOracle.Observation s)
    (faithful : AgreesOnCovered candidate)
    (pre : Steps (RefStep o) k (refInit A t) r) (p n : Nat) :
    extend provide candidate r p n = candidate r p n := by
  cases hit : locate r p n with
  | none => simp [extend,hit]
  | some s =>
    cases domain : covered s with
    | false => simp [extend,hit,domain]
    | true =>
      have known := (HistoryOracle.locate_iff pre).mp hit
      exact (at_covered known domain provide _).trans (faithful known domain).symm

theorem agrees (provide : (s : Site) → HistoryOracle.Observation s)
    (pre : Steps (RefStep o) k (refInit A t) r) (p n : Nat) :
    extend provide compareRequests r p n = compareRequests r p n :=
  agrees_with provide (fun _ _ => rfl) pre p n

/-- Substituting the source observations preserves the entire native trace
    language on compiled inputs, including prefixes after unclassified sites.
    Those other sites explicitly retain the candidate's structural rule. -/
theorem trace_iff (provide : (s : Site) → HistoryOracle.Observation s) :
    Trace (RefFire (extend provide compareRequests)) fs (refInit A t) r ↔
      Trace (RefFire compareRequests) fs (refInit A t) r := by
  constructor
  · intro path
    exact OracleTransport.trace path (.nil : Steps _ 0 (refInit A t) _)
      (fun reach p n _ => (agrees provide reach p n).symm)
  · intro path
    exact OracleTransport.trace path (.nil : Steps _ 0 (refInit A t) _)
      (fun reach p n _ => agrees provide reach p n)

theorem physical (provide : (s : Site) → HistoryOracle.Observation s) (ct : t.Closed)
    (path : Trace Framed fs (init A t) g) :
    let r : RefState := ⟨erase g,fs.reverse⟩
    Trace (RefFire (extend provide compareRequests)) fs (refInit A t) r ∧
      (∀ k, ResidualRequestReadback.atFuel r k = GroupedKeyedObservation.atFuel (graphOf g) k) ∧
      ∀ v, RetainedRoot.physical (graphOf g) v ↔ ResidualRequestReadback.observation.denotes r v :=
  ⟨(trace_iff provide).mpr (ResidualRequestReadback.native_frames ct path),
    ResidualRequestReadback.finite_read ct path,ResidualRequestReadback.agreement ct path⟩

def meaning (remaining : Paired) : Paired := fun r p n =>
  if (locate r p n).any covered then HistoryOracle.paired r p n else remaining r p n

/-- Only occurrences outside the identified source domain remain a fan-answer
    obligation. The external relation on them is independent of the machine. -/
def RemainingAnswers (remaining : Paired) (candidate : Oracle) : Prop :=
  ∀ {r p n A t k}, t.Closed → Steps (RefStep candidate) k (refInit A t) r →
    ActiveAt nativeSignature r.net p n .dupPos .dupNeg → (locate r p n).any covered = false →
    (candidate r p n = true ↔ remaining r p n)

theorem answers_iff (faithful : AgreesOnCovered candidate) :
    Answers (meaning remaining) candidate ↔ RemainingAnswers remaining candidate := by
  constructor
  · intro allSites r p n A t k ct pre live outside
    simpa [meaning,outside] using allSites ct pre live
  · intro outside r p n A t k ct pre live
    cases dom : (locate r p n).any covered with
    | false => simpa [meaning,dom] using outside ct pre live dom
    | true =>
      obtain ⟨s,hit,valid⟩ := (Option.any_eq_true ..).mp dom
      have known := (HistoryOracle.locate_iff pre).mp hit
      simpa [meaning,dom,HistoryOracle.paired,faithful known valid] using (preserves (d := true) known valid).symm

theorem meets_iff_original {R M : Type} {B : Implementation R M} {read : Observer R M}
    {relation : Paired} {interp : Interpretation R M} {F : Cost.Bound} {obs : ReferenceObservation}
    (provide : (s : Site) → HistoryOracle.Observation s) (faithful : AgreesOnCovered candidate) :
    MeetsSpec relation (extend provide candidate) B interp read F obs ↔
      MeetsSpec relation candidate B interp read F obs :=
  OracleTransport.meets_iff (fun _ pre p n _ => agrees_with provide faithful pre p n)

/-- Decomposition also applies to the original grouped machine, whose
    separate spurious-halt counterexample rules out global soundness. -/
theorem meets_iff_remaining (remaining : Paired) (provide : (s : Site) → HistoryOracle.Observation s) :
    MeetsSpec (meaning remaining) (extend provide compareRequests) GroupedRequestMachine.implementation
      GroupedRefinement.interpretation RetainedRoot.physical (fun _ u => u) ResidualRequestReadback.observation ↔
    RemainingAnswers remaining compareRequests ∧
      (∀ {A t k r}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
        Schedule.Terminal (RefStep compareRequests) r →
        ∃ v, ResidualRequestReadback.observation.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) → ∃ k r,
        Steps (RefStep compareRequests) k (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep compareRequests) r) := by
  have ok : AgreesOnCovered compareRequests := fun _ _ => rfl
  rw [meets_iff_original provide ok,ResidualRequestReadback.meets_iff,answers_iff ok]

end S8S10.PortOrigin.SourceChoiceReplay
