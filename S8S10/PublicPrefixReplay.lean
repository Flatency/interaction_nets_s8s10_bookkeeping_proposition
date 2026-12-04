import S8S10.SourcePrefixReplay

namespace S8S10.PortOrigin.PublicPrefixReplay

open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)
open SourcePrefixReplay (Lookup accepts bounded semantic completeWith)

structure Observers where
  history : (s : HistoryOracle.Site) → HistoryOracle.Observation s
  ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe
  comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe

/-- The executable observers preceding the dynamic-binder source search,
    in the same order as the public reference specification. -/
def base (v : Observers) : Lookup := fun r p n =>
  ForkChainSpec.query v.history r p n <|> NestedProjectionSpec.query r p n <|>
    NestedSpreadTable.query r p n <|> OmegaSocketSpec.query v.ann v.comm r p n

theorem base_eq (v w : Observers) (ct : t.Closed)
    (pre : Steps (RefStep prior) k (refInit A t) r) :
    base v r p n = base w r p n := by
  have early : ForkChainSpec.query v.history r p n = ForkChainSpec.query w.history r p n := by
    have same (b) := (ForkChainSpec.query_iff (p := p) (n := n) (bit := b) v.history ct pre).trans
      (ForkChainSpec.query_iff w.history ct pre).symm
    cases h : ForkChainSpec.query v.history r p n with
    | some b => exact ((same b).mp h).symm
    | none =>
      cases j : ForkChainSpec.query w.history r p n with
      | none => rfl
      | some d => exact False.elim (by simpa [h] using (same d).mpr j)
  simp only [base,early,OmegaSocketSpec.query,SpreadCopyPairingSpec.query,
    SpreadCopyDevelopment.query_agrees ct pre,SpreadCopyCrossing.query_agrees ct pre]

noncomputable abbrev reference (v : Observers) (remaining : Paired) :=
  ResidualSourceSpec.reference v.history (ForkChainSpec.extend (NestedProjectionSpec.extend
    (NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm) (FanBindingSearch.extend remaining))))

private theorem decide_choice (x : Option Bool) (P : Prop) [Decidable P]
    [Decidable (x = some true ∨ x = none ∧ P)] :
    decide (x = some true ∨ x = none ∧ P) = x.getD (decide P) := by
  cases x with
  | none => by_cases h : P <;> simp [h]
  | some b => cases b <;> simp

private theorem getD_choice (x y : Option Bool) (b : Bool) :
    (x <|> y).getD b = x.getD (y.getD b) := by cases x <;> rfl

theorem at_fan (v : Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    open Classical in reference v rem r p n =
      (semantic (base v) r p n).getD (decide (rem r p n)) := by
  classical
  simp only [reference,ResidualSourceSpec.reference,ThreeUseSourceCompletion.withResidual,
    IdentityForkReplay.oracle,semantic,base,ForkChainSpec.query,ResidualSourceSpec.query,
    ForkChainSpec.extend,decide_choice,getD_choice]
  have proj : decide (NestedProjectionSpec.extend
      (NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm) (FanBindingSearch.extend rem)) r p n) =
      (NestedProjectionSpec.query r p n).getD (decide (NestedSpreadSpec.extendUsing
        (DynamicBinderSpec.query v.ann v.comm) (FanBindingSearch.extend rem) r p n)) := by
    by_cases gate : t = NestedProjectionMeeting.source
    · subst t
      simp [NestedProjectionSpec.extend,RefState.source_of_steps ct pre,(NestedProjectionSpec.at_site_all A pre live).1]
    · have off : r.source? ≠ some NestedProjectionMeeting.source := by simpa [RefState.source_of_steps ct pre] using gate
      simp [NestedProjectionSpec.extend,NestedProjectionSpec.query,off]
  rw [proj]
  simp only [NestedSpreadSpec.extendUsing,decide_choice,DynamicBinderSpec.query,FanBindingSearch.support,getD_choice]
  have remaining : decide (FanBindingSearch.extend rem r p n) =
      (if FanBindingSearch.Covered r p n then some true else none).getD (decide (rem r p n)) := by
    by_cases hit : FanBindingSearch.Covered r p n <;> simp [FanBindingSearch.extend,hit]
  rw [remaining]
  cases IdentityForkOracle.combined v.history r p n <;>
    cases ThreeUseSourceCompletion.residual r p n <;> rfl

private def emits (o : Oracle) : Lookup := fun r p n => some (o r p n)

/-- At a genuinely uncovered pair both remaining relations induce legal
    reference steps at the same principals. No claim about the binding
    correctness of either patch follows from absence of a witness. -/
theorem unresolved_choices (v : Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (miss : semantic (base v) r p n = none) (b : Bool) :
    ∃ f u, RefFire (reference v (fun _ _ _ => b = true)) r f u ∧
      (f.positiveId,f.negativeId) = (p,n) ∧ f.action.pairing = some b := by
  have pick : reference v (fun _ _ _ => b = true) r p n = b := by
    rw [at_fan v _ ct pre live,miss]
    simp
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl b)
  have step := RefFire.fire (oracle := reference v (fun _ _ _ => b = true)) live (pick.symm ▸ rule)
  exact ⟨_,_,step,rfl,congrArg some pick⟩

private theorem emits_iff (path : Trace (RefFire prior) fs r u) :
    accepts (emits o) r.past fs = true ↔ Trace (RefFire o) fs r u := by
  have eq (fallback : Oracle) : completeWith (emits o) fallback = o := rfl
  rw [SourcePrefixReplay.accepts_iff path]
  simp only [eq]
  exact ⟨fun all => all o,fun h _ => h⟩

private theorem same_trace (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u)
    (agree : ∀ {s m i j}, Steps (RefStep compareRequests) m (refInit A t) s →
      HistoryOracle.LiveFan s i j → o s i j = other s i j) :
    Trace (RefFire o) fs r u ↔ Trace (RefFire other) fs r u := by
  rw [← emits_iff path,← emits_iff path]
  induction path generalizing k with
  | nil => rfl
  | @cons r f s fs u e _ ih =>
    have before : f.before = r.net := by cases e; rfl
    have past : s.past = f :: r.past := by cases e; rfl
    simp only [accepts,before,← past,Bool.and_eq_true_iff]
    rw [ih (pre.snoc ⟨_,e⟩)]
    cases h : f.action.pairing with
    | none => rfl
    | some d =>
      have live := SourcePrefixReplay.fan_active e h
      simp only [emits,Option.all_some,agree pre live]

/-- Reuse the finite replay criterion for any public family which realizes
    the supplied partial lookup on every reachable fan pair. -/
theorem reference_iff_of_lookup (q : Lookup) (ref : Paired → Oracle)
    (agrees : ∀ rem {l s i j}, Steps (RefStep compareRequests) l (refInit A t) s → HistoryOracle.LiveFan s i j →
      open Classical in ref rem s i j = (semantic q s i j).getD (decide (rem s i j)))
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) :
    (∀ rem, Trace (RefFire (ref rem)) fs r u) ↔
      ∃ m, ∀ l ≥ m, accepts (bounded q l) r.past fs = true := by
  classical
  rw [← SourcePrefixReplay.finite_prefix,SourcePrefixReplay.accepts_iff path]
  constructor
  · intro all fallback
    apply (same_trace pre path (o := ref (fun s a b => fallback s a b = true)) ?_).mp
      (all _)
    intro s m i j reach live
    rw [agrees _ reach live]
    simp [completeWith]
  · intro all rem
    apply (same_trace pre path (other := completeWith (semantic q)
      (fun s i j => decide (rem s i j))) ?_).mpr (all _)
    exact fun reach live => agrees rem reach live

/-- Exact finite criterion for the oracle occurring in
    DynamicBinderSpec.reference_meets_iff, with *every* remaining relation.
    It requires no outside-answer, normalization or termination premise. -/
theorem reference_iff (v : Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) :
    (∀ rem, Trace (RefFire (reference v rem)) fs r u) ↔
      ∃ m, ∀ l ≥ m, accepts (bounded (base v) l) r.past fs = true :=
  reference_iff_of_lookup (base v) (reference v) (fun rem {_ _ _ _} reach live => at_fan v rem ct reach live) pre path

theorem observer_trace (v w : Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (path : Trace (RefFire compareRequests) fs r u) :
    Trace (RefFire (reference v rem)) fs r u ↔ Trace (RefFire (reference w rem)) fs r u := by
  apply same_trace pre path
  intro s k i j reach live
  rw [at_fan v rem ct reach live,at_fan w rem ct reach live]
  simp only [semantic,base_eq v w ct reach]

/-- A certificate obtained with a single set of source observers and one
    finite budget works for all observers and all remaining relations. -/
theorem certificate_iff (v : Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) :
    (∃ m, accepts (bounded (base v) m) r.past fs = true) ↔
      ∀ w rem, Trace (RefFire (reference w rem)) fs r u := by
  constructor
  · rintro ⟨m,ok⟩ w rem
    have certified := (reference_iff v ct pre path).mpr
      ⟨m,fun _ h => SourcePrefixReplay.enlarge ok h⟩ rem
    exact (observer_trace v w rem ct pre path).mp certified
  · intro all
    obtain ⟨m,ok⟩ := (reference_iff v ct pre path).mp (all v)
    exact ⟨m,ok m (Nat.le_refl _)⟩

theorem sound (v : Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (hit : semantic (base v) r p n = some b) : compareRequests r p n = b := by
  cases c : ForkChainSpec.query v.history r p n with
  | some d =>
    obtain rfl : d = b := by simpa [semantic,base,c] using hit
    exact SourceCoverageTrace.candidate_bit ct pre live ((ForkChainSpec.query_iff v.history ct pre).mp c)
  | none =>
    by_cases eq : t = NestedProjectionMeeting.source
    · subst t
      obtain ⟨q,bit⟩ := NestedProjectionSpec.at_site_all A pre live
      obtain rfl : true = b := by simpa [semantic,base,c,q] using hit
      exact bit
    · have off : r.source? ≠ some NestedProjectionMeeting.source := by simpa [RefState.source_of_steps ct pre] using eq
      simp only [semantic,base,c,NestedProjectionSpec.query,if_neg off] at hit
      cases s : NestedSpreadRecognition.locate r p n with
      | some m =>
        have q := NestedSpreadTable.answer ct pre s
        obtain rfl : true = b := by simpa [q] using hit
        exact (NestedSpreadTable.physical ct pre s).2.1
      | none =>
        simp only [NestedSpreadTable.query,s] at hit
        cases z : OmegaSocketSpec.query v.ann v.comm r p n with
        | some d =>
          obtain rfl : d = b := by simpa [z] using hit
          exact (OmegaSocketSpec.answer ct pre z).2
        | none =>
          have fresh : FanBindingSearch.support r p n = some b := by simpa [z] using hit
          obtain ⟨ms,witness⟩ := FanBindingSearch.support_iff.mp fresh
          cases b with
          | false => exact (DynamicBinderSpec.agreement ct pre ⟨ms,false,witness⟩).2
          | true => exact (FanBindingSearch.agreement ct pre ⟨ms,witness⟩).2

/-- A successful frozen-operand source query determines the public rule and
    the physical successor. The readback statement covers every finite quiet
    continuation from that successor, for any unresolved pairing relation. -/
theorem cross_frozen (v : Observers) (rem : Paired) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (hit : FrozenFanContact.query r p n moves = some true) :
    NestedSpreadReplay.Crosses r p n true (fun _ => reference v rem) := by
  obtain ⟨live,bit⟩ := FanBindingSearch.agreement ct pre ⟨moves,hit⟩
  apply NestedSpreadReplay.cross_of_answer ct pre live bit
  intro _
  rw [at_fan v rem ct pre live]
  have covered := FanBindingSearch.support_iff.mpr
    (show ∃ ms, FanBindingSearch.Witness r p n ms true from ⟨moves,hit⟩)
  cases old : base v r p n with
  | none => simp [semantic,old,covered]
  | some b =>
    have h := sound v ct pre live (show semantic (base v) r p n = some b by simp [semantic,old])
    simpa [semantic,old] using h.symm.trans bit

theorem native_of_verified (v : Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (checked : Trace HistoryOracle.VerifiedFire fs r u) :
    Trace (RefFire compareRequests) fs r u ∧ accepts (bounded (base v) 0) r.past fs = true := by
  induction checked generalizing k with
  | nil => exact ⟨.nil,rfl⟩
  | @cons r f s fs u verified tail ih =>
    obtain ⟨⟨prior,edge⟩,proof⟩ := verified
    have seen (b) (bit : f.action.pairing = some b) : ForkChainSpec.query v.history r f.positiveId f.negativeId = some b :=
      (ForkChainSpec.query_iff v.history ct pre).mpr (.inl (.inl (.inl ((HistoryOracle.query_iff pre).mp (proof b bit)))))
    have step := SourcePrefixReplay.switch_step (other := compareRequests) edge (fun b bit =>
      sound v ct pre (SourcePrefixReplay.fan_active edge bit) (by simp [semantic,base,seen b bit]))
    obtain ⟨rest,ok⟩ := ih (pre.snoc ⟨f,step⟩)
    have before : f.before = r.net := by cases edge; rfl
    have past : s.past = f :: r.past := by cases edge; rfl
    refine ⟨.cons step rest,?_⟩
    rw [accepts,before,← past,ok,Bool.and_true]
    cases bit : f.action.pairing with
    | none => rfl
    | some d => simp [bounded,base,seen d bit]

/-- Older binding certificates, including the repeated-call and open
    examples, lift to the public reference from the same reachable state. -/
theorem of_verified (v : Observers) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (checked : Trace HistoryOracle.VerifiedFire fs r u) :
    accepts (bounded (base v) 0) r.past fs = true ∧
      ∀ w rem, Trace (RefFire (reference w rem)) fs r u := by
  obtain ⟨native,ok⟩ := native_of_verified v ct pre checked
  exact ⟨ok,(certificate_iff v ct pre native).mp ⟨0,ok⟩⟩

/-- Totality on reachable active pairs is equivalent to finite
    certification of every scheduler prefix from the compiled input.
    Presence asks only for some source answer, before comparing its bit. -/
theorem coverage_iff (v : Observers) (ct : t.Closed) (A : Placement) :
    (∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
      (semantic (base v) r p n).isSome = true) ↔
    ∀ {fs u}, Trace (RefFire compareRequests) fs (refInit A t) u →
      ∃ m, accepts (bounded (base v) m) [] fs = true :=
  SourcePrefixReplay.coverage_iff_prefixes (base v) A t (fun pre live hit => sound v ct pre live hit)

/-- After the earlier observers miss, the remaining obligation for the
    current dynamic fragment is existence of a source redex and lexical
    occurrences. This is equivalent to replay of every finite schedule
    under all completions of the public reference. -/
theorem windows_iff (v : Observers) (ct : t.Closed) (A : Placement) :
    (∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
      base v r p n = none → ∃ s b, FiniteSourceHistory.Reach (FiniteSourceHistory.initial t) s ∧
        FanBindingSearch.SourceWindow r p n s b) ↔
    ∀ {fs u}, Trace (RefFire compareRequests) fs (refInit A t) u →
      ∀ w rem, Trace (RefFire (reference w rem)) fs (refInit A t) u := by
  have cert {fs u} (path : Trace (RefFire compareRequests) fs (refInit A t) u) :=
    certificate_iff v ct (.nil : Steps (RefStep compareRequests) 0 _ _) path
  constructor
  · intro find fs u path
    apply (cert path).mp
    apply (coverage_iff v ct A).mp _ path
    intro k r p n pre live
    cases h : base v r p n with
    | some b => simp [semantic,h]
    | none =>
      obtain ⟨s,b,legal,seen⟩ := find pre live h
      have yes := (FanBindingSearch.support_window (RefState.source_of_steps ct pre)).mpr ⟨s,legal,seen⟩
      simp [semantic,h,yes]
  · intro all k r p n pre live miss
    have ok := (coverage_iff v ct A).mpr (fun path => (cert path).mpr (all path)) pre live
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp ok
    have yes : FanBindingSearch.support r p n = some b := by simpa [semantic,miss] using hit
    obtain ⟨s,legal,seen⟩ := (FanBindingSearch.support_window (RefState.source_of_steps ct pre)).mp yes
    exact ⟨s,b,legal,seen⟩

theorem physical (v : Observers) (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (run : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      graphOf (FrontCopyReplay.decode u) = target ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      (∀ term, FrontCopyTerminal.fanObservation.denotes u term ↔ RetainedRoot.physical target term) ∧
      (∀ term, AmbientCopySpec.reference.denotes u term ↔ AmbientCopySpec.physical target term) ∧
      ((∃ m, accepts (bounded (base v) m) r.past fs = true) ↔
        ∀ w rem, Trace (RefFire (reference w rem)) fs r u) := by
  obtain ⟨fs,u,path,cost,net,fuel,root⟩ := FrontCopyPrefixRead.lift ct pre run
  exact ⟨fs,u,path,cost,net,fuel,root,fun _ => net ▸ Iff.rfl,certificate_iff v ct pre path⟩

/-- A finite-prefix coverage proof discharges the pairing premise of the
    public theorem for every interpretation of the still-unrecognized sites. -/
theorem meets_of_prefixes (v : Observers) (rem : Paired)
    (certify : ∀ {A t fs u}, t.Closed → Trace (RefFire compareRequests) fs (refInit A t) u →
      ∃ m, accepts (bounded (base v) m) [] fs = true) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm) (FanBindingSearch.extend rem)
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (reference v rem)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining := by
  apply DynamicBinderSpec.reference_meets_iff
  intro A t k r p n ct _ _ other _ pre live history identity residual fork nested spread crossing socket dynamic
  have full := (coverage_iff v ct A).mpr (fun path => certify ct path) pre live
  by_cases newSite : FanBindingSearch.Covered r p n
  · simp [FanBindingSearch.extend,newSite,(FanBindingSearch.agreement ct pre newSite).2]
  have off : r.source? ≠ some NestedProjectionMeeting.source := by simpa [RefState.source_of_steps ct pre] using other
  simp [semantic,base,ForkChainSpec.query,ResidualSourceSpec.query,IdentityForkOracle.combined,
    HistoryOracle.queryWith,history,IdentityForkOracle.query,identity,residual,ForkChainMeeting.query,fork,
    NestedProjectionSpec.query,off,NestedSpreadTable.query,nested,OmegaSocketSpec.query,
    SpreadCopyPairingSpec.query,SpreadCopyDevelopment.queryWith,spread,SpreadCopyCrossing.queryWith,
    crossing,OmegaSocketCoverage.query,socket,FanBindingSearch.support,newSite,DynamicBinderSpec.support,dynamic] at full

end S8S10.PortOrigin.PublicPrefixReplay
