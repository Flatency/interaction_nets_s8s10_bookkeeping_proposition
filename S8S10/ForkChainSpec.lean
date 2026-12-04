import S8S10.ForkChainMeeting
import S8S10.ResidualSourceSpec

namespace S8S10.PortOrigin.ForkChainSpec

open Schedule (Steps)
open FiniteSourceHistory (initial run)
open RepeatedLocalHistory (subtree)
open ForkChainMeeting (locate)
open FrontCopyFanHistory (compareRequests)

/-- The source development may move the redex. Its marked input and the
    four lexical tables observed after its contraction determine the bit. -/
def Evidence (t : Term) (r : RefState) (p n : Nat) (bit : Bool) : Prop :=
  ∃ m moves late actual, locate r p n = some m ∧
    run (initial t) moves = some late ∧ subtree late actual = subtree (initial t) m.cut ∧
    PreservesBinding (BindingChoice.binding (ForkChainMeeting.table r p n m
      (moves ++ [actual]) (IdentityForkSourceTable.refs actual m.fork moves.length))) bit

theorem chain_iff (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    ForkChainMeeting.query r p n = some bit ↔ Evidence t r p n bit := by
  constructor
  · intro choice
    obtain ⟨m,hit,selected⟩ := Option.bind_eq_some_iff.mp choice
    exact ⟨m,[],initial t,m.cut,hit,rfl,rfl,
      (((BindingChoice.select_eq_some_iff _ _).mp selected).2 bit).mpr rfl⟩
  · rintro ⟨m,moves,late,actual,hit,legal,intact,keeps⟩
    have relocated := ForkChainMeeting.source_wires ct pre hit legal intact
    have immediate := ForkChainMeeting.source_wires (moves := []) (actual := m.cut) ct pre hit rfl rfl
    rw [relocated,← immediate] at keeps
    have answer := (ForkChainMeeting.classified ct pre hit).1
    have selected := answer
    simp only [ForkChainMeeting.query,hit] at selected
    exact (((BindingChoice.select_eq_some_iff _ _).mp selected).2 bit |>.mp keeps) ▸ answer

/-- Both witnesses determine the same native bit on prefixes of any oracle. -/
theorem overlap (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (fresh : Evidence t r p n b) (old : ResidualSourceSpec.Supported t r p n c) : b = c := by
  obtain ⟨m,loc,_⟩ := Option.bind_eq_some_iff.mp ((chain_iff ct pre).mpr fresh)
  obtain ⟨ann,physical⟩ := ForkChainMeeting.classified ct pre loc
  have bAnn := Option.some.inj (((chain_iff ct pre).mpr fresh).symm.trans ann)
  rw [bAnn]
  rcases old with (registered | identity) | residual
  · obtain ⟨s,known,rest⟩ := registered
    have supported : HistoryOracle.SupportedChoice r p n c := ⟨s,known,rest⟩
    cases dom : SourceChoiceReplay.covered s with
    | true =>
      exact physical.symm.trans ((FrontCopySourceChoices.covered known dom).trans
        ((SourceChoiceReplay.preserves known dom).mp supported))
    | false =>
      cases s <;> try contradiction
      case useGrid j =>
        obtain ⟨⟨_,_,path⟩,live,grid⟩ := known
        exact Option.some.inj ((HistoryOracle.query_at_grid path live grid).symm.trans
          ((HistoryOracle.query_iff path).mpr supported))
  · have pick := (SourceHistoryCompletion.fork_iff ct pre).mp identity
    obtain ⟨⟨cut,d⟩,recognized,_⟩ := Option.bind_eq_some_iff.mp pick
    exact Option.some.inj ((IdentityForkOracle.classified ct pre recognized).2.2.1.symm.trans pick)
  · obtain ⟨_,_,_,_,live,_⟩ := ForkChainMeeting.located ct pre loc
    exact (ThreeUseSourceCompletion.residual_sound ct pre live
      (ThreeUseSourceCompletion.residual_iff.mpr residual)).1.symm

def Supported (t : Term) (r : RefState) (p n : Nat) (bit : Bool) : Prop :=
  ResidualSourceSpec.Supported t r p n bit ∨ Evidence t r p n bit

def query (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (r : RefState) (p n : Nat) :=
  (ResidualSourceSpec.query provide r p n).orElse fun _ => ForkChainMeeting.query r p n

theorem query_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    query provide r p n = some bit ↔ Supported t r p n bit := by
  unfold Supported
  rw [← ResidualSourceSpec.query_iff provide ct pre,← chain_iff ct pre]
  cases old : ResidualSourceSpec.query provide r p n with
  | none => simp [query,old]
  | some c =>
    simp only [query,old,Option.orElse_some,Option.some.injEq]
    refine ⟨Or.inl,?_⟩
    rintro (eq | new)
    · exact eq
    · exact (overlap ct pre ((chain_iff ct pre).mp new)
        ((ResidualSourceSpec.query_iff provide ct pre).mp old)).symm

def oracle (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) : Oracle :=
  fun r p n => (query provide r p n).getD (fallback r p n)

theorem oracle_of_supported (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) (hit : Supported t r p n bit) :
    oracle provide fallback r p n = bit := by
  simp [oracle,(query_iff provide ct pre).mpr hit]

def extend (remaining : Paired) : Paired := fun r p n =>
  ForkChainMeeting.query r p n = some true ∨ (ForkChainMeeting.query r p n = none ∧ remaining r p n)

abbrev PairedAt (remaining : Paired) := ResidualSourceSpec.PairedAt (extend remaining)

theorem paired_iff (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    PairedAt remaining r p n ↔ Supported t r p n true ∨
      ((¬ ∃ b, Supported t r p n b) ∧ remaining r p n) := by
  rw [PairedAt,ResidualSourceSpec.paired_iff ct pre]
  by_cases seen : ∃ b, ResidualSourceSpec.Supported t r p n b
  · have unionSeen : ∃ b, Supported t r p n b := seen.imp fun _ h => Or.inl h
    simp only [seen,unionSeen,not_true_eq_false,false_and,or_false]
    unfold Supported
    refine ⟨Or.inl,?_⟩
    rintro (old | fresh)
    · exact old
    · obtain ⟨b,old⟩ := seen
      exact (overlap ct pre fresh old).symm ▸ old
  · have absent (b) : ¬ ResidualSourceSpec.Supported t r p n b := fun h => seen ⟨b,h⟩
    simp only [Supported,absent,false_or,extend,← chain_iff ct pre]
    cases ForkChainMeeting.query r p n <;> simp

/-- Only cuts missed by the previous observers and the arbitrary-depth
    chain observer still require agreement with the remaining relation. -/
def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    ThreeUseSourceCompletion.residual r p n = none → locate r p n = none →
    (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff : ResidualSourceSpec.Outside (extend remaining) ↔ Outside remaining := by
  constructor
  · intro all A t k r p n ct aff beta pre live reg identity residual miss
    simpa [extend,ForkChainMeeting.query,miss] using all ct aff beta pre live reg identity residual
  · intro rest A t k r p n ct aff beta pre live reg identity residual
    cases h : locate r p n with
    | none =>
      simpa [extend,ForkChainMeeting.query,h] using rest ct aff beta pre live reg identity residual h
    | some m =>
      obtain ⟨answer,physical⟩ := ForkChainMeeting.classified ct pre h
      simp [extend,answer,physical]

theorem candidate_answers : Answers (PairedAt remaining) compareRequests ↔ Outside remaining :=
  ResidualSourceSpec.candidate_answers.trans outside_iff

/-- A supplied executable fallback is constrained only where the full union
    has no witness. This also applies to prefixes produced by a different oracle. -/
def Completes (fallback : Oracle) (remaining : Paired) : Prop :=
  ∀ {A t k r p n prior}, t.Closed → Steps (RefStep prior) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → (¬ ∃ b, Supported t r p n b) →
      (fallback r p n = true ↔ remaining r p n)

private theorem completes (h : Completes fallback remaining) :
    ResidualSourceSpec.Completes (fun r p n => (ForkChainMeeting.query r p n).getD (fallback r p n))
      (extend remaining) := by
  intro A t k r p n prior ct pre live missing residual
  cases ans : ForkChainMeeting.query r p n with
  | some b => simp [extend,ans]
  | none =>
    have noUnion : ¬ ∃ b, Supported t r p n b := by
      rintro ⟨b,(old | three) | chain⟩
      · exact missing ⟨b,old⟩
      · have hit := ThreeUseSourceCompletion.residual_iff.mpr three
        simp [residual] at hit
      · have hit := (chain_iff ct pre).mpr chain
        simp [ans] at hit
    simpa [extend,ans] using h ct pre live noUnion

theorem meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (completion : Completes fallback remaining) (outside : Outside remaining) :
    MeetsSpec (PairedAt remaining) (oracle provide fallback)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ ResidualSourceSpec.RemainingSourceObligations := by
  have implementation : oracle provide fallback = ThreeUseSourceCompletion.withResidual provide
      (fun r p n => (ForkChainMeeting.query r p n).getD (fallback r p n)) := by
    funext r p n
    cases h : IdentityForkOracle.combined provide r p n <;> cases hr : ThreeUseSourceCompletion.residual r p n <;>
      simp [oracle,query,ResidualSourceSpec.query,ThreeUseSourceCompletion.withResidual,
        IdentityForkReplay.oracle,h,hr]
  rw [implementation]
  exact ResidualSourceSpec.meets_iff provide (completes completion) (outside_iff.mpr outside)

theorem reference_meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : Outside remaining) :
    MeetsSpec (PairedAt remaining) (ResidualSourceSpec.reference provide (extend remaining))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ ResidualSourceSpec.RemainingSourceObligations :=
  ResidualSourceSpec.reference_meets_iff provide (outside_iff.mpr outside)

end S8S10.PortOrigin.ForkChainSpec
