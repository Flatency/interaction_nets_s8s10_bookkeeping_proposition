import S8S10.ThreeUseSourceCompletion
import S8S10.IdentityNormalDriver

namespace S8S10.PortOrigin.ResidualSourceSpec

open Schedule (Steps)
open ThreeUseSourceCompletion (residual withResidual)
open FrontCopyFanHistory (compareRequests)

/-- The residual observation runs on the verified input and reads the four
    routes first. A missing observation is delegated to the remaining relation. -/
def extend (remaining : Paired) : Paired := fun r p n =>
  residual r p n = some true ∨ (residual r p n = none ∧ remaining r p n)

def PairedAt (remaining : Paired) : Paired :=
  SourceOracleCompletion.meaning (IdentityForkOracle.extend (extend remaining))

/-- Independent positive evidence for either native choice. -/
def Supported (t : Term) (r : RefState) (p n : Nat) (b : Bool) : Prop :=
  SourceHistoryCompletion.Supported t r p n b ∨ ThreeUseSourceCompletion.Evidence r p n b

def query (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (r : RefState) (p n : Nat) :=
  (IdentityForkOracle.combined provide r p n).orElse fun _ => residual r p n

theorem query_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    query provide r p n = some b ↔ Supported t r p n b := by
  unfold Supported
  rw [← SourceHistoryCompletion.combined_iff provide ct pre,← ThreeUseSourceCompletion.residual_iff]
  cases old : IdentityForkOracle.combined provide r p n with
  | none => simp [query,old]
  | some c =>
    simp only [query,old,Option.orElse_some,Option.some.injEq]
    refine ⟨Or.inl,?_⟩
    rintro (eq | extra)
    · exact eq
    · exact (ThreeUseSourceCompletion.compatible ct pre (ThreeUseSourceCompletion.residual_iff.mp extra)
        ((SourceHistoryCompletion.combined_iff provide ct pre).mp old)).symm

theorem paired_iff (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    PairedAt remaining r p n ↔ Supported t r p n true ∨ ((¬ ∃ b, Supported t r p n b) ∧ remaining r p n) := by
  rw [PairedAt,SourceHistoryCompletion.meaning_iff _ ct pre]
  cases res : residual r p n with
  | none => simp [Supported,← ThreeUseSourceCompletion.residual_iff,res,extend]
  | some b =>
    have extra := ThreeUseSourceCompletion.residual_iff.mp res
    simp only [Supported,← ThreeUseSourceCompletion.residual_iff,res,Option.some.injEq,extend,
      reduceCtorEq,false_and,or_false]
    by_cases any : ∃ c, SourceHistoryCompletion.Supported t r p n c
    · obtain ⟨c,found⟩ := any
      have eq := ThreeUseSourceCompletion.compatible ct pre extra found
      subst c
      by_cases pos : b = true
      · cases pos
        simp [found]
      · simp [pos]
    · simp [any]

/-- On the three-use input every live fan in every local schedule has a
    source witness. The two branches of the equivalence classify both bits. -/
theorem three_use_coverage (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (pre : Steps (RefStep compareRequests) k ThreeUseSourceCompletion.initial r)
    (live : HistoryOracle.LiveFan r p n) :
    query provide r p n = some true ∧ ∀ b, Supported ThreeUseLocalDomain.source r p n b ↔ b = true := by
  obtain ⟨fs,path,_⟩ := pre.labels
  have prior := (ThreeUseSourceCompletion.candidate_traces.mpr path).steps
  obtain ⟨_,_,hit,_⟩ := ThreeUseSourceCompletion.at_pair prior live
  have correct (b : Bool) := query_iff (p := p) (n := n) (b := b) (A := allLAPP)
    provide ThreeUseLocalDomain.closed pre
  have picked := (correct true).mpr (.inr (ThreeUseSourceCompletion.residual_iff.mp hit))
  exact ⟨picked,fun b => by rw [← correct,picked,Option.some.injEq,eq_comm]⟩

/-- The fallback is unconstrained wherever any of the three source probes
    gives evidence. This condition quantifies histories of arbitrary oracles. -/
def Completes (fallback : Oracle) (remaining : Paired) : Prop :=
  ∀ {A t k r p n prior}, t.Closed → Steps (RefStep prior) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → (¬ ∃ b, SourceHistoryCompletion.Supported t r p n b) →
    residual r p n = none → (fallback r p n = true ↔ remaining r p n)

private theorem completes (h : Completes fallback remaining) :
    SourceHistoryCompletion.Completes (fun r p n => (residual r p n).getD (fallback r p n)) (extend remaining) := by
  intro A t k r p n prior ct pre live missing
  cases found : residual r p n with
  | none => simpa [extend,found] using h ct pre live missing found
  | some b => simp [extend,found]

/-- The local candidate is compared with the remaining source relation
    only when all recognized source observations miss the pair. -/
def Outside (remaining : Paired) : Prop :=
  ∀ {A t k r p n}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) →
    Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    HistoryOracle.locate r p n = none → IdentityForkRecognition.locate r p n = none →
    residual r p n = none → (compareRequests r p n = true ↔ remaining r p n)

theorem outside_iff : IdentityForkOracle.Outside (extend remaining) ↔ Outside remaining := by
  constructor
  · intro all A t k r p n ct aff beta pre live old fork miss
    simpa [extend,miss] using all ct aff beta pre live old fork
  · intro rest A t k r p n ct aff beta pre live old fork
    cases found : residual r p n with
    | none => simpa [extend,found] using rest ct aff beta pre live old fork found
    | some b =>
      obtain ⟨rfl,localBit,_⟩ := ThreeUseSourceCompletion.residual_sound ct pre live found
      simp [extend,found,localBit]

theorem candidate_answers : Answers (PairedAt remaining) compareRequests ↔ Outside remaining :=
  (SourceOracleCompletion.candidate_answers (remaining := IdentityForkOracle.extend (extend remaining))
    .frontCopy).trans (IdentityForkOracle.outside_iff.trans outside_iff)

/-- These reducible inputs now have terminal conversion proofs at their
    stated placements. Closed beta-normal operands may have repeated uses. -/
def Discharged (A : Placement) (t : Term) : Prop :=
  (∃ x, t = IdentityBetaRead.source x ∧ A [] = true ∧ x.Closed ∧ x.normal = true) ∨
  refInit A t = ThreeUseSourceCompletion.initial

private theorem sound (ct : t.Closed) (known : Discharged A t)
    (done_ : ReferenceDriver.finish? compareRequests k (refInit A t) = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  rcases known with ⟨x,rfl,eager,closed,normal⟩ | initial
  · exact IdentityNormalDriver.driver_sound eager closed normal done_
  · have eq := compileRoot_injective_source (A := A) (B := allLAPP) ct ThreeUseLocalDomain.closed
      (congrArg (fun s : RefState => graphOf s.net) initial)
    rw [eq]
    exact ThreeUseSourceCompletion.driver_sound (initial ▸ done_)

def RemainingSourceObligations : Prop :=
  (∀ {A t k r}, t.Closed → (∃ u, t.Beta u) → ¬ Discharged A t →
    ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
  (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
    t ≠ ThreeUseLocalDomain.source → FrontCopyFanRefinement.BoundedCopies allLAPP t)

theorem meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (completion : Completes fallback remaining) (outside : Outside remaining) :
    MeetsSpec (PairedAt remaining) (withResidual provide fallback)
        FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
        (fun _ u => u) AmbientCopySpec.reference ↔ RemainingSourceObligations := by
  have bridge := SourceHistoryCompletion.meets_iff provide (completes completion)
    (B := FrontCopyMachine.implementation) (I := FrontCopyFanRefinement.interpretation)
    (read := AmbientCopySpec.physical) (F := fun _ u => u) (obs := AmbientCopySpec.reference)
  refine bridge.trans ((IdentityForkOracle.meets_iff provide (outside_iff.mpr outside)).trans ?_)
  constructor
  · rintro ⟨correct,bounded⟩
    exact ⟨fun ct red _ done_ => correct ct red done_,fun ct aff red nf _ => bounded ct aff red nf⟩
  · rintro ⟨correct,bounded⟩
    constructor
    · intro A t k r ct red done_
      by_cases known : Discharged A t
      · exact sound ct known done_
      · exact correct ct red known done_
    · intro t ct aff red nf
      by_cases eq : t = ThreeUseLocalDomain.source
      · exact eq ▸ ThreeUseSourceCompletion.bounded
      · exact bounded ct aff red nf eq

/-- A mathematical reference can decide the remaining relation for free.
    The covered part is still computed from the finite source observations. -/
noncomputable def reference (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (remaining : Paired) : Oracle :=
  open Classical in withResidual provide (fun r p n => decide (remaining r p n))

private theorem completion_by_decision (remaining : Paired) :
    open Classical in Completes (fun r p n => decide (remaining r p n)) remaining := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _
  exact decide_eq_true_iff

theorem answers (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (remaining : Paired) :
    Answers (PairedAt remaining) (reference provide remaining) :=
  fun ct pre live => SourceHistoryCompletion.answers_at provide (completes (completion_by_decision remaining)) ct pre live

/-- Equality at each actual scheduled site has exactly the remaining local
    proof obligation. No source normalization or terminal test enters it. -/
theorem agrees_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) :
    OracleTransport.AgreeOnRuns compareRequests (reference provide remaining) ↔ Outside remaining := by
  rw [← candidate_answers]
  constructor
  · intro equal r p n A t k ct pre live
    rw [equal ct pre p n live]
    exact SourceHistoryCompletion.answers_at provide (completes (completion_by_decision remaining)) ct pre live
  · intro correct A t r k ct pre p n live
    exact Bool.eq_iff_iff.mpr ((correct ct pre live).trans
      (SourceHistoryCompletion.answers_at provide (completes (completion_by_decision remaining)) ct pre live).symm)

theorem reference_meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : Outside remaining) :
    MeetsSpec (PairedAt remaining) (reference provide remaining)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ RemainingSourceObligations :=
  meets_iff provide (completion_by_decision remaining) outside

end S8S10.PortOrigin.ResidualSourceSpec
