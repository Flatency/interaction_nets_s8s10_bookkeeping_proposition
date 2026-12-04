import S8S10.NestedProjectionTerminal
import S8S10.NamedSourceObligations

namespace S8S10.PortOrigin.NestedProjectionSpec

open NestedProjectionMeeting (initial source table)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)

/-- Read the two copies at the root beta event of the nested-projection input. -/
def query (r : RefState) (p n : Nat) : Option Bool :=
  if r.source? = some source then BindingChoice.select (table [[]] r p n) else none

/-- All placements of this source use its four wire lists. A different
    decoded source consults the remaining relation. -/
def extend (remaining : Paired) : Paired := fun r p n =>
  if r.source? = some source then query r p n = some true else remaining r p n

theorem at_site_all (A : Placement) (pre : Steps (RefStep compareRequests) k (refInit A source) r)
    (live : HistoryOracle.LiveFan r p n) :
    query r p n = some true ∧ compareRequests r p n = true := by
  have found := NestedProjectionMeeting.classified_all (moves := [[]]) A pre live (by decide)
    (show FiniteSourceHistory.run (FiniteSourceHistory.initial source) [[]] = some _ from rfl)
  have input := RefState.source_of_steps NestedProjectionMeeting.closed pre
  exact ⟨by simp [query,input,found.1],found.2.2⟩

theorem at_site (pre : Steps (RefStep compareRequests) k initial r) (live : HistoryOracle.LiveFan r p n) :
    query r p n = some true ∧ compareRequests r p n = true :=
  at_site_all NestedProjectionMeeting.eager pre live

/-- The root-beta query returns exactly the bit that preserves the four
    bindings in any nonempty legal development of this source. -/
theorem query_iff (pre : Steps (RefStep compareRequests) k (refInit A source) r)
    (live : HistoryOracle.LiveFan r p n) (nonempty : moves ≠ [])
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some final) :
    query r p n = some bit ↔ PreservesBinding (BindingChoice.binding (table moves r p n)) bit := by
  have selected := (at_site_all A pre live).1
  have meaning := (NestedProjectionMeeting.classified_all A pre live nonempty legal).2.1 bit
  rw [selected, Option.some.injEq, meaning, eq_comm]

def oracle (fallback : Oracle) : Oracle := fun r p n => (query r p n).getD (fallback r p n)

/-- Native candidate runs and source-directed runs coincide frame by frame,
    regardless of the supplied fallback and choice of enabled redex. -/
theorem traces (A : Placement) (fallback : Oracle) :
    Schedule.Trace (RefFire (oracle fallback)) fs (refInit A source) u ↔
      Schedule.Trace (RefFire compareRequests) fs (refInit A source) u := by
  have agrees {s k} (pre : Steps (RefStep compareRequests) k (refInit A source) s) (i j)
      (live : HistoryOracle.LiveFan s i j) : oracle fallback s i j = compareRequests s i j := by
    obtain ⟨query,cmp⟩ := at_site_all A pre live
    simp [oracle,query,cmp]
  constructor
  · intro path
    have go {s t xs} (tr : Schedule.Trace (RefFire (oracle fallback)) xs s t) {k}
        (pre : Steps (RefStep compareRequests) k (refInit A source) s) :
        Schedule.Trace (RefFire compareRequests) xs s t := by
      induction tr generalizing k with
      | nil => exact .nil
      | cons e _ ih =>
        have native := OracleTransport.fire e compareRequests (fun i j h => (agrees pre i j h).symm)
        exact .cons native (ih (pre.snoc ⟨_,native⟩))
    exact go path .nil
  · intro path
    exact OracleTransport.trace path (.nil (s := refInit A source)) agrees

/-- The residual comparison excludes the nested projection at every
    placement, after the previous source observations have missed. -/
def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    t ≠ source → Steps (RefStep compareRequests) k (refInit A t) r →
    HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    ThreeUseSourceCompletion.residual r p n = none → ForkChainMeeting.locate r p n = none →
    (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff : ForkChainSpec.Outside (extend remaining) ↔ Outside remaining := by
  constructor
  · intro all A t k r p n ct aff red other pre live reg direct residual chain
    have gate : r.source? ≠ some source := by simpa [RefState.source_of_steps ct pre] using other
    simpa only [extend,if_neg gate] using all ct aff red pre live reg direct residual chain
  · intro rest A t k r p n ct aff red pre live reg direct residual chain
    by_cases same : t = source
    · subst t
      have found := at_site_all A pre live
      have gate := RefState.source_of_steps ct pre
      simp [extend,gate,found.1,found.2]
    · have gate : r.source? ≠ some source := by simpa [RefState.source_of_steps ct pre] using same
      simpa only [extend,if_neg gate] using rest ct aff red same pre live reg direct residual chain

theorem candidate_answers :
    Answers (ForkChainSpec.PairedAt (extend remaining)) compareRequests ↔ Outside remaining :=
  ForkChainSpec.candidate_answers.trans outside_iff

/-- The nested projection has a verified terminal conversion at every
    placement and a bounded all-LAPP run. Neither proof needs further
    hypotheses about other inputs. -/
def Remaining : Prop :=
  (∀ {A t k r}, t.Closed → (∃ u, t.Beta u) → ¬ ResidualSourceSpec.Discharged A t →
    ¬ NamedSourceObligations.Known (refInit A t) → t ≠ source →
    ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
  (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
    t ≠ ThreeUseLocalDomain.source → t ≠ source → FrontCopyFanRefinement.BoundedCopies allLAPP t)

theorem remaining_iff : NamedSourceObligations.Remaining ↔ Remaining := by
  constructor
  · rintro ⟨convert, bound⟩
    exact ⟨fun ct red old named _ hit => convert ct red old named hit,
      fun ct aff red nf old _ => bound ct aff red nf old⟩
  · rintro ⟨convert, bound⟩
    constructor
    · intro A t k r ct red old named hit
      by_cases known : t = source
      · subst t
        exact NestedProjectionTerminal.driver_sound hit
      · exact convert ct red old named known hit
    · intro t ct aff red nf old
      by_cases known : t = source
      · subst t
        exact NestedProjectionTerminal.bounded allLAPP
      · exact bound ct aff red nf old known

theorem reference_meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : Outside remaining) :
    MeetsSpec (ForkChainSpec.PairedAt (extend remaining))
      (ResidualSourceSpec.reference provide (ForkChainSpec.extend (extend remaining)))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ Remaining :=
  (NamedSourceObligations.reference_meets_iff provide (outside_iff.mpr outside)).trans remaining_iff

end S8S10.PortOrigin.NestedProjectionSpec
