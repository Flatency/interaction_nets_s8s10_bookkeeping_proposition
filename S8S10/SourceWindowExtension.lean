import S8S10.GroupedSourceCoverage

namespace S8S10.PortOrigin.SourceWindowExtension

open Schedule (Steps Trace)
open SourcePrefixReplay (Lookup semantic bounded accepts)
open FrontCopyFanHistory (compareRequests)

def Sound (q : Lookup) := ∀ {A t k r p n b}, t.Closed →
  Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
  q r p n = some b → compareRequests r p n = b

/-- Unobserved sites remain parameters of the public reference. -/
def extend (q : Lookup) (rem : Paired) : Paired := fun r p n =>
  match q r p n with
  | some b => b = true
  | none => rem r p n

noncomputable abbrev reference (q : Lookup) (v : PublicPrefixReplay.Observers) (rem : Paired) :=
  ForkOperandReplay.reference v (extend q rem)

def base (q : Lookup) (v : PublicPrefixReplay.Observers) : Lookup := fun r p n =>
  q r p n <|> ForkOperandReplay.base v r p n

theorem at_fan (sound : Sound q) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    open Classical in reference q v rem r p n = (semantic (base q v) r p n).getD (decide (rem r p n)) := by
  classical
  rw [reference,ForkOperandReplay.at_fan v _ ct pre live]
  cases h : q r p n with
  | none => simp [semantic,base,extend,h]
  | some b =>
    cases old : semantic (ForkOperandReplay.base v) r p n with
    | none => simp [semantic,base,extend,h]
    | some d =>
      have same := (ForkOperandReplay.semantic_sound v ct pre live old).symm.trans (sound ct pre live h)
      simp [semantic,base,h,same]

theorem semantic_sound (sound : Sound q) (v : PublicPrefixReplay.Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (hit : semantic (base q v) r p n = some b) : compareRequests r p n = b := by
  cases h : q r p n with
  | none =>
    apply ForkOperandReplay.semantic_sound v ct pre live
    simpa [semantic,base,h] using hit
  | some d =>
    obtain rfl : d = b := by simpa [semantic,base,h] using hit
    exact sound ct pre live h

theorem cross (sound : Sound q) (v : PublicPrefixReplay.Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (h : q r p n = some b) : NestedSpreadReplay.Crosses r p n b (fun _ => reference q v rem) := by
  apply NestedSpreadReplay.cross_of_answer ct pre live (sound ct pre live h)
  intro _
  classical
  rw [at_fan sound v rem ct pre live]
  simp [semantic,base,h]

theorem replay_iff (sound : Sound q) (v : PublicPrefixReplay.Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (path : Trace (RefFire compareRequests) fs r u) :
    (∀ rem, Trace (RefFire (reference q v rem)) fs r u) ↔ ∃ m, accepts (bounded (base q v) m) r.past fs = true := by
  rw [PublicPrefixReplay.reference_iff_of_lookup (base q v) (reference q v)
    (fun rem {_ _ _ _} reach live => at_fan sound v rem ct reach live) pre path]
  exact ⟨fun ⟨m,h⟩ => ⟨m,h m (Nat.le_refl _)⟩,
    fun ⟨m,h⟩ => ⟨m,fun _ le => SourcePrefixReplay.enlarge h le⟩⟩

/-- A further source lookup may certify either patch. Only its successful
    sites supplement the earlier witnesses in the coverage obligation. -/
def Covers (q : Lookup) (v : PublicPrefixReplay.Observers) (A : Placement) (t : Term) :=
  ∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    PublicPrefixReplay.base v r p n = none → (q r p n).isSome = true ∨ GroupedSourceCoverage.Window t r p n

theorem prefixes_iff (sound : Sound q) (v : PublicPrefixReplay.Observers) (ct : t.Closed) (A : Placement) :
    Covers q v A t ↔ ∀ {fs u}, Trace (RefFire compareRequests) fs (refInit A t) u →
      ∃ m, accepts (bounded (base q v) m) [] fs = true := by
  rw [← SourcePrefixReplay.coverage_iff_prefixes (base q v) A t (fun pre live h => semantic_sound sound v ct pre live h)]
  constructor
  · intro cover k r p n pre live
    cases hit : q r p n with
    | some b => simp [semantic,base,hit]
    | none =>
      have old : (semantic (ForkOperandReplay.base v) r p n).isSome = true := by
        apply (GroupedSourceCoverage.at_fan v ct pre live).mpr
        cases prev : PublicPrefixReplay.base v r p n with
        | some b => exact Or.inl rfl
        | none =>
          rcases cover pre live prev with yes | w
          · simp [hit] at yes
          · exact Or.inr w
      simpa [semantic,base,hit] using old
  · intro all k r p n pre live prev
    cases hit : q r p n with
    | some b => exact Or.inl rfl
    | none =>
      have old : (semantic (ForkOperandReplay.base v) r p n).isSome = true := by
        simpa [semantic,base,hit] using all pre live
      have yes := (GroupedSourceCoverage.at_fan v ct pre live).mp old
      exact Or.inr (by simpa [prev] using yes)

theorem meets_of_windows (sound : Sound q) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (cover : ∀ {t}, t.Closed → ∀ A, Covers q v A t) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm)
      (FanBindingSearch.extend (ForkChildReference.extend (ForkOperandReplay.extend (extend q rem))))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (reference q v rem)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  apply ForkChildReference.meets_of_residual
  intro A t k r p n ct pre live old noChild
  cases op : ForkOperandReplay.locate r p n with
  | some cut =>
    exact Or.inr (by simp [ForkOperandReplay.extend,op,(ForkOperandReplay.agreement ct pre live op).2])
  | none =>
    rcases cover ct A pre live old with yes | ⟨cut,site⟩ | child | hist
    · obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp yes
      exact Or.inr (by simp [ForkOperandReplay.extend,op,extend,hit,sound ct pre live hit])
    · have loc := (GroupedOperandCoverage.locate_iff ct pre).mpr site
      simp [op] at loc
    · exact (noChild child).elim
    · exact Or.inl hist

end S8S10.PortOrigin.SourceWindowExtension
