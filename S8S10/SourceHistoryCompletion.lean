import S8S10.IdentityForkReplay
import S8S10.IdentityForkPhysicalPorts

namespace S8S10.PortOrigin.SourceHistoryCompletion

open Schedule (Steps Trace)
open IdentityForkRecognition (locate)
open IdentityForkSourceTable (refs table)
open FiniteSourceHistory (initial run)
open RepeatedLocalHistory (subtree)
open IdentityForkOracle (combined)

/-- The witness names the marked redex at the actual source event and checks
    its lexical wires. Its address and preceding source steps are existential. -/
def ForkEvidence (t : Term) (r : RefState) (p n : Nat) (bit : Bool) : Prop :=
  ∃ cut d moves late actual, locate r p n = some (cut,d) ∧
    run (initial t) moves = some late ∧ subtree late actual = subtree (initial t) cut ∧
    PreservesBinding (BindingChoice.binding
      (table r cut d (moves ++ [actual]) (refs actual d moves.length))) bit

theorem fork_iff (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    ForkEvidence t r p n bit ↔ IdentityForkOracle.query r p n = some bit := by
  constructor
  · rintro ⟨cut,d,moves,late,actual,hit,legal,intact,keeps⟩
    have physical := IdentityForkPhysicalPorts.relocated_table ct pre hit legal intact
    rw [← physical,IdentityForkPhysicalPorts.table_eq ct pre hit] at keeps
    obtain ⟨_,valid,answer,_⟩ := IdentityForkOracle.classified ct pre hit
    exact (valid bit |>.mp keeps) ▸ answer
  · intro answer
    obtain ⟨⟨cut,d⟩,hit,selected⟩ := Option.bind_eq_some_iff.mp answer
    refine ⟨cut,d,[],initial t,cut,hit,rfl,rfl,?_⟩
    exact (((BindingChoice.select_eq_some_iff _ _).mp selected).2 bit).mpr rfl

/-- The two observations agree even when the earlier history was generated
    by an arbitrary oracle, including choices outside either domain. -/
private theorem overlap (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (old : HistoryOracle.Located s r p n) (fresh : locate r p n = some (cut,d)) :
    HistoryOracle.SupportedChoice r p n true := by
  have bit := (IdentityForkOracle.classified ct pre fresh).2.2.2
  cases domain : SourceChoiceReplay.covered s with
  | true =>
    exact (SourceChoiceReplay.preserves old domain).mpr
      ((FrontCopySourceChoices.covered old domain).symm.trans bit)
  | false =>
    cases s <;> try contradiction
    case useGrid use =>
      obtain ⟨⟨_,_,run⟩,live,found⟩ := old
      exact (HistoryOracle.query_iff run).mp (HistoryOracle.query_at_grid run live found)

/-- Union of binding witnesses, with neither recognizer taking semantic priority. -/
def Supported (t : Term) (r : RefState) (p n : Nat) (bit : Bool) : Prop :=
  HistoryOracle.SupportedChoice r p n bit ∨ ForkEvidence t r p n bit

theorem combined_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    combined provide r p n = some bit ↔ Supported t r p n bit := by
  unfold Supported
  rw [fork_iff ct pre,← HistoryOracle.queryWith_iff provide pre]
  cases h : HistoryOracle.queryWith provide r p n with
  | none => simp [combined,h]
  | some b =>
    simp only [combined,h,Option.orElse_some,Option.some.injEq]
    refine ⟨Or.inl,?_⟩
    rintro (eq | fresh)
    · exact eq
    · obtain ⟨⟨cut,d⟩,hit,_⟩ := Option.bind_eq_some_iff.mp fresh
      obtain ⟨s,old,_,_⟩ := (HistoryOracle.queryWith_iff provide pre).mp h
      have oldAnn := (HistoryOracle.queryWith_iff provide pre).mpr (overlap ct pre old hit)
      have newAnn := (IdentityForkOracle.classified ct pre hit).2.2.1
      exact (Option.some.inj (h.symm.trans oldAnn)).trans (Option.some.inj (newAnn.symm.trans fresh))

/-- On a covered pair the reference result is independent of both the chosen
    developments and the behavior of its completion at other pairs. -/
theorem stable (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (evidence : Supported t r p n bit) (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (fallback : Oracle) : IdentityForkReplay.oracle provide fallback r p n = bit := by
  simp [IdentityForkReplay.oracle,(combined_iff provide ct pre).mpr evidence]

/-- The public pairing predicate has this source-only characterization on
    compiled inputs. An absent answer and a supported COMM are distinct. -/
theorem meaning_iff (remaining : Paired) (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r) :
    SourceOracleCompletion.meaning (IdentityForkOracle.extend remaining) r p n ↔
      Supported t r p n true ∨ ((¬ ∃ b, Supported t r p n b) ∧ remaining r p n) := by
  let w := HistoryOracle.witness
  have spec (b : Bool) := combined_iff (p := p) (n := n) (bit := b) w ct pre
  simp only [← spec]
  cases old : HistoryOracle.locate r p n with
  | some s =>
    have known := (HistoryOracle.locate_iff pre).mp old
    obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp ((HistoryOracle.domain_iff pre).mpr ⟨_,known⟩)
    change HistoryOracle.queryWith w r p n = some b at found
    simp [SourceOracleCompletion.meaning,old,combined,found,← HistoryOracle.queryWith_iff w pre]
  | none =>
    have absent : HistoryOracle.queryWith w r p n = none := by simp [HistoryOracle.queryWith,old]
    cases fresh : locate r p n with
    | none =>
      simp [SourceOracleCompletion.meaning,old,IdentityForkOracle.extend,fresh,combined,absent,IdentityForkOracle.query]
    | some data =>
      obtain ⟨cut,d⟩ := data
      obtain ⟨_,valid,answer,_⟩ := IdentityForkOracle.classified ct pre fresh
      simp [SourceOracleCompletion.meaning,old,IdentityForkOracle.extend,fresh,combined,absent,answer,
        (valid true).mpr rfl]

/-- A computable fallback only needs to decide the still-unobserved pairs.
    This condition places no constraint on it inside the union. -/
def Completes (fallback : Oracle) (remaining : Paired) : Prop :=
  ∀ {A t k r p n prior}, t.Closed → Steps (RefStep prior) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → (¬ ∃ bit, Supported t r p n bit) →
    (fallback r p n = true ↔ remaining r p n)

theorem answers_at (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (completion : Completes fallback remaining) (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) :
    IdentityForkReplay.oracle provide fallback r p n = true ↔
      SourceOracleCompletion.meaning (IdentityForkOracle.extend remaining) r p n := by
  rw [meaning_iff remaining ct pre]
  have spec (b : Bool) := combined_iff (p := p) (n := n) (bit := b) provide ct pre
  cases h : combined provide r p n with
  | some b => simp [IdentityForkReplay.oracle,← spec,h]
  | none =>
    have missing : ¬ ∃ bit, Supported t r p n bit := by simp [← spec,h]
    simp [IdentityForkReplay.oracle,← spec,h,completion ct pre live missing]

/-- Substitution in the specification works for any implementation, observer
    and cost bound, without a candidate-agreement hypothesis. -/
theorem meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (completion : Completes fallback remaining) {B : Implementation R M} {I : Interpretation R M}
    {read : Observer R M} {F : Cost.Bound} {obs : ReferenceObservation} :
    let meaning := SourceOracleCompletion.meaning (IdentityForkOracle.extend remaining)
    MeetsSpec meaning (IdentityForkReplay.oracle provide fallback) B I read F obs ↔
      MeetsSpec meaning (SourceOracleCompletion.oracle provide (IdentityForkOracle.extend remaining)) B I read F obs := by
  apply OracleTransport.AgreeOnRuns.meets_iff
  intro A t r k ct pre p n live
  have lhs := answers_at provide completion ct pre live
  exact Bool.eq_iff_iff.mpr (lhs.trans (SourceOracleCompletion.at_pair provide _ pre).symm)

end S8S10.PortOrigin.SourceHistoryCompletion
