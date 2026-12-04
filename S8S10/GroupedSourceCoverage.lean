import S8S10.GroupedOperandCoverage

namespace S8S10.PortOrigin.GroupedSourceCoverage

open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)
open SourcePrefixReplay (semantic bounded accepts)
open ForkOperandReplay (reference base)
open GroupedOperandCoverage (SourceSite)

/-- Available independent evidence after the preceding observers miss.
    For an operand, the use groups are recovered from its two producer
    histories. The source test inspects the object and one binder. -/
def Window (t : Term) (r : RefState) (p n : Nat) : Prop :=
  (∃ cut, OperandRequestHistory.anchor r p n = some cut ∧ SourceSite t r p n cut) ∨
  ForkChildReference.Covered r p n ∨
  ∃ s b, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s ∧ FanBindingSearch.SourceWindow r p n s b

def Covers (v : PublicPrefixReplay.Observers) (A : Placement) (t : Term) : Prop :=
  ∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    PublicPrefixReplay.base v r p n = none → Window t r p n

private theorem alt (x y : Option Bool) :
    (x <|> y).isSome = true ↔ x.isSome = true ∨ y.isSome = true := by cases x <;> simp

theorem at_fan (v : PublicPrefixReplay.Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    (semantic (base v) r p n).isSome = true ↔
      (PublicPrefixReplay.base v r p n).isSome = true ∨ Window t r p n := by
  have operand : (ForkOperandReplay.query r p n).isSome = true ↔
      ∃ cut, OperandRequestHistory.anchor r p n = some cut ∧ SourceSite t r p n cut := by
    constructor
    · intro yes
      cases h : ForkOperandReplay.locate r p n with
      | none => simp [ForkOperandReplay.query,h] at yes
      | some cut => exact ⟨cut,(GroupedOperandCoverage.locate_iff ct pre).mp h⟩
    · rintro ⟨cut,h⟩
      rw [(ForkOperandReplay.agreement ct pre live ((GroupedOperandCoverage.locate_iff ct pre).mpr h)).1]
      rfl
  have child : (ForkChildSearch.query r p n).isSome = true ↔ ForkChildReference.Covered r p n := by
    constructor
    · intro yes
      obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp yes
      exact ((ForkChildSearch.query_iff ct pre).mp h).1
    · exact fun h => Option.isSome_iff_exists.mpr ⟨false,(ForkChildSearch.query_iff ct pre).mpr ⟨h,rfl⟩⟩
  have script : (FanBindingSearch.support r p n).isSome = true ↔
      ∃ s b, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s ∧ FanBindingSearch.SourceWindow r p n s b := by
    constructor
    · intro yes
      obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp yes
      obtain ⟨s,h,w⟩ := (FanBindingSearch.support_window (RefState.source_of_steps ct pre)).mp hit
      exact ⟨s,b,h,w⟩
    · rintro ⟨s,b,h,w⟩
      exact Option.isSome_iff_exists.mpr ⟨b,(FanBindingSearch.support_window (RefState.source_of_steps ct pre)).mpr ⟨s,h,w⟩⟩
  simp only [semantic,base,ForkChildSearch.base,alt,operand,child,script,Window]
  simp only [or_assoc,or_left_comm,or_comm]

theorem total_iff (v : PublicPrefixReplay.Observers) (ct : t.Closed) (A : Placement) :
    Covers v A t ↔ ∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → (semantic (base v) r p n).isSome = true := by
  constructor
  · intro cover k r p n pre live
    apply (at_fan v ct pre live).mpr
    cases h : PublicPrefixReplay.base v r p n with
    | none => exact .inr (cover pre live h)
    | some b => exact .inl rfl
  · intro covered k r p n pre live miss
    have h := (at_fan v ct pre live).mp (covered pre live)
    simpa only [miss,Option.isSome_none,Bool.false_eq_true,false_or] using h

/-- All reachable active pairs have source witnesses exactly when each
    finite schedule can be certified. The budget may depend on the prefix. -/
theorem prefixes_iff (v : PublicPrefixReplay.Observers) (ct : t.Closed) (A : Placement) :
    Covers v A t ↔ ∀ {fs u}, Trace (RefFire compareRequests) fs (refInit A t) u →
      ∃ m, accepts (bounded (base v) m) [] fs = true :=
  (total_iff v ct A).trans (SourcePrefixReplay.coverage_iff_prefixes (base v) A t
    (fun pre live h => ForkOperandReplay.semantic_sound v ct pre live h))

theorem replay_iff (v : PublicPrefixReplay.Observers) (ct : t.Closed) (A : Placement) :
    Covers v A t ↔ ∀ {fs u}, Trace (RefFire compareRequests) fs (refInit A t) u →
      ∀ rem, Trace (RefFire (reference v rem)) fs (refInit A t) u := by
  rw [prefixes_iff v ct A]
  constructor
  · intro checked fs u run
    obtain ⟨m,h⟩ := checked run
    exact (ForkOperandReplay.replay_iff v ct .nil run).mpr ⟨m,fun _ le => SourcePrefixReplay.enlarge h le⟩
  · intro all fs u run
    obtain ⟨m,h⟩ := (ForkOperandReplay.replay_iff v ct .nil run).mp (all run)
    exact ⟨m,h m (Nat.le_refl _)⟩

/-- Exact finite certification discharges the pairing premise of the
    public theorem, leaving its two source normalization obligations. -/
theorem meets_of_prefixes (v : PublicPrefixReplay.Observers) (rem : Paired)
    (certify : ∀ {A t fs u}, t.Closed → Trace (RefFire compareRequests) fs (refInit A t) u →
      ∃ m, accepts (bounded (base v) m) [] fs = true) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm)
      (FanBindingSearch.extend (ForkChildReference.extend (ForkOperandReplay.extend rem)))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (reference v rem)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  apply ForkOperandReplay.meets_of_windows
  intro A t k r p n ct pre live miss
  have window := (prefixes_iff v ct A).mpr (fun run => certify ct run) pre live miss
  rcases window with ⟨cut,source⟩ | old
  · exact Or.inl (Option.isSome_iff_exists.mpr ⟨cut,(GroupedOperandCoverage.locate_iff ct pre).mpr source⟩)
  · exact Or.inr old

end S8S10.PortOrigin.GroupedSourceCoverage
