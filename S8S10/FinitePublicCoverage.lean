import S8S10.PrunedNativeCoverage
import S8S10.SourceWindowExtension
import S8S10.SourceExhaustion

namespace S8S10.PortOrigin.FinitePublicCoverage

open NativeCoverageTree (Bounded Covered)
open SourcePrefixReplay (Lookup bounded semantic)
open SourceWindowExtension (Sound Covers base)
open FrontCopyFanHistory (compareRequests)
open FiniteSourceHistory (initial check)
open PublicPrefixReplay (Observers)
open Schedule (Steps Trace)

/-- The two budgets bound different searches: source contractions per witness,
    and structural steps along each native schedule. -/
def audit (q : Lookup) (v : Observers) (src native : Nat) (A : Placement) (t : Term) : Bool :=
  PrunedNativeCoverage.check (bounded (base q v) src) native A t

theorem audit_eq (ct : t.Closed) : audit q v m n A t =
    NativeCoverageTree.check (bounded (base q v) m) compareRequests n (refInit A t) :=
  PrunedNativeCoverage.check_eq ct

theorem semantic_iff (sound : Sound q) (v : Observers) (ct : t.Closed) (A : Placement) :
    Covered (semantic (base q v)) compareRequests (refInit A t) ↔ Covers q v A t := by
  rw [SourceWindowExtension.prefixes_iff sound v ct A, ← SourcePrefixReplay.coverage_iff_prefixes
    (base q v) A t (fun pre live h => SourceWindowExtension.semantic_sound sound v ct pre live h)]
  constructor
  · intro all k r p n pre live
    exact Option.isSome_iff_exists.mpr ⟨_,all pre live⟩
  · intro all k r p n pre live
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (all pre live)
    exact hit.trans (congrArg some (SourceWindowExtension.semantic_sound sound v ct pre live hit).symm)

private theorem driver_iff (ct : t.Closed) :
    (ReferenceDriver.finish? compareRequests n (refInit A t)).isSome = true ↔
      Bounded compareRequests n (refInit A t) := by
  rw [NativeDriverBound.finish_iff_bound ct]
  exact ⟨fun h _ _ pre => h _ _ pre,fun h _ _ pre => h pre⟩

/-- Acceptance is sound even when the source has infinite beta developments. -/
theorem audit_sound (sound : Sound q) (ct : t.Closed) (ok : audit q v m n A t = true) :
    (ReferenceDriver.finish? compareRequests n (refInit A t)).isSome = true ∧ Covers q v A t := by
  rw [audit_eq ct] at ok
  obtain ⟨length,sites⟩ := NativeCoverageTree.check_iff.mp ok
  refine ⟨driver_iff ct |>.mpr length,(semantic_iff sound v ct A).mp ?_⟩
  intro k r p j pre live
  exact SourcePrefixReplay.finite_hit.mpr ⟨m,fun _ more => SourcePrefixReplay.enlarge_hit (sites pre live) more⟩

/-- If the earlier observers already cover the whole tree, any sound
    extension certifies it with zero additional source-search fuel. -/
theorem audit_of_base (sound : Sound q) (ct : t.Closed)
    (old : NativeCoverageTree.check (PublicPrefixReplay.base v) compareRequests n (refInit A t) = true) :
    audit q v 0 n A t = true := by
  obtain ⟨bound,known⟩ := NativeCoverageTree.check_iff.mp old
  rw [audit_eq ct]
  apply NativeCoverageTree.check_iff.mpr
  refine ⟨bound,?_⟩
  intro k r p j pre live
  have filled := known pre live
  have existsBit : (base q v r p j).isSome = true := by
    simp only [base,ForkOperandReplay.base,ForkChildSearch.base,filled]
    cases q r p j <;> cases ForkOperandReplay.query r p j <;> rfl
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp existsBit
  have correct := SourceWindowExtension.semantic_sound sound v ct pre live
    (show semantic (base q v) r p j = some b by simp [semantic,hit])
  simp [bounded,hit,correct]

/-- Exhausting the source tree also certifies negative answers. -/
theorem answer_eq_support {r : RefState} (src : r.source? = some t)
    (exhausted : check (fun _ => true) m (initial t) = true) (p n : Nat) :
    FanBindingSearch.answer r p n m = FanBindingSearch.support r p n := by
  apply Option.ext
  intro b
  rw [FanBindingSearch.answer_iff,FanBindingSearch.support_iff]
  constructor
  · rintro ⟨xs,_,hit⟩
    exact ⟨xs,hit⟩
  · rintro ⟨xs,hit⟩
    obtain ⟨s,path,_⟩ := (FanBindingSearch.witness_iff src).mp hit
    exact ⟨xs,SourceExhaustion.length_of_check exhausted path,hit⟩

theorem audit_iff_of_exhausted (sound : Sound q) (ct : t.Closed)
    (exhausted : check (fun _ => true) m (initial t) = true) :
    audit q v m n A t = true ↔
      (ReferenceDriver.finish? compareRequests n (refInit A t)).isSome = true ∧ Covers q v A t := by
  refine ⟨audit_sound sound ct,?_⟩
  rintro ⟨halt,cover⟩
  rw [audit_eq ct]
  apply NativeCoverageTree.check_iff.mpr
  refine ⟨(driver_iff ct).mp halt,?_⟩
  intro k r p j pre live
  simpa only [bounded,semantic,answer_eq_support (RefState.source_of_steps ct pre) exhausted] using
    (semantic_iff sound v ct A).mpr cover pre live

/-- An executable failed search locates a real gap in the unbounded source
    semantics once both kinds of exhaustion have been verified. The endpoint
    retains the very history at which the witness was missing. -/
theorem uncovered (sound : Sound q) (ct : t.Closed)
    (exhausted : check (fun _ => true) m (initial t) = true)
    (halt : (ReferenceDriver.finish? compareRequests n (refInit A t)).isSome = true)
    (failed : audit q v m n A t = false) :
    ∃ r p j fs, NativeCoverageTree.gap (bounded (base q v) m) compareRequests n (refInit A t) = some (r,p,j) ∧
      Trace (RefFire compareRequests) fs (refInit A t) r ∧ fs.length < n ∧ HistoryOracle.LiveFan r p j ∧
      semantic (base q v) r p j = none := by
  rw [audit_eq ct] at failed
  obtain ⟨r,p,j,fs,loc,path,len,live,miss⟩ := NativeCoverageTree.bounded_failure ((driver_iff ct).mp halt) failed
  refine ⟨r,p,j,fs,loc,path,len,live,?_⟩
  have bad : semantic (base q v) r p j ≠ some (compareRequests r p j) := by
    simpa only [bounded,semantic,answer_eq_support (RefState.source_of_steps ct path.steps) exhausted] using miss
  cases hit : semantic (base q v) r p j with
  | none => rfl
  | some b => exact (bad (hit.trans (congrArg some
      (SourceWindowExtension.semantic_sound sound v ct path.steps live hit).symm))).elim

private theorem monotone (q : Lookup) : NativeUniformBudget.Monotone (bounded q) :=
  fun le hit => SourcePrefixReplay.enlarge_hit hit le

private theorem finite_iff (q : Lookup) : (∃ m, bounded q m r p j = some d) ↔ semantic q r p j = some d :=
  ⟨fun ⟨_,hit⟩ => SourcePrefixReplay.finite_hit.mpr ⟨_,fun _ le => SourcePrefixReplay.enlarge_hit hit le⟩,
   fun hit => by
    obtain ⟨m,all⟩ := SourcePrefixReplay.finite_hit.mp hit
    exact ⟨m,all m (Nat.le_refl _)⟩⟩

/-- One budget for all histories of a halting input, without any bound on
    the beta tree, including inputs with an infinite source development. -/
theorem exists_audit_iff (sound : Sound q) (ct : t.Closed) :
    (∃ m, audit q v m n A t = true) ↔
      (ReferenceDriver.finish? compareRequests n (refInit A t)).isSome = true ∧ Covers q v A t := by
  simp only [audit_eq ct]
  rw [NativeUniformBudget.uniform_iff (q := bounded (base q v)) (monotone _),driver_iff ct,← semantic_iff sound v ct A]
  apply and_congr_right
  intro _
  exact ⟨fun all _ _ _ _ pre live => (finite_iff _).mp (all pre live),
    fun all _ _ _ _ pre live => (finite_iff _).mpr (all pre live)⟩

/-- A finite horizon checks every schedule through that many structural
    interactions. Longer computations need not halt. -/
def auditPrefix (q : Lookup) (v : Observers) (src horizon : Nat) (A : Placement) (t : Term) :=
  NativeUniformBudget.checkPrefix (bounded (base q v) src) compareRequests horizon (refInit A t)

theorem covers_iff_horizons (sound : Sound q) (ct : t.Closed) :
    Covers q v A t ↔ ∀ h, ∃ m, auditPrefix q v m h A t = true := by
  rw [← semantic_iff sound v ct A]
  constructor
  · intro cover h
    apply (NativeUniformBudget.prefix_uniform_iff (q := bounded (base q v)) (monotone _)).mpr
    exact fun _ pre live => (finite_iff _).mpr (cover pre live)
  · intro all k r p j pre live
    apply (finite_iff _).mp
    exact (NativeUniformBudget.prefix_uniform_iff (q := bounded (base q v)) (monotone _)).mp
      (all (k+1)) (Nat.lt_succ_self k) pre live

/-- Coverage on one input makes every completion agree on whole frame
    sequences in both directions, even for a suffix of a nonterminating run. -/
theorem trace_iff (sound : Sound q) (ct : t.Closed) (cover : Covers q v A t)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (rem : Paired) :
    Trace (RefFire compareRequests) fs r u ↔ Trace (RefFire (SourceWindowExtension.reference q v rem)) fs r u := by
  classical
  have same {j s p n} (reach : Steps (RefStep compareRequests) j (refInit A t) s) (live : HistoryOracle.LiveFan s p n) :
      SourceWindowExtension.reference q v rem s p n = compareRequests s p n := by
    rw [SourceWindowExtension.at_fan sound v rem ct reach live,(semantic_iff sound v ct A).mpr cover reach live]
    rfl
  constructor
  · intro path
    exact OracleTransport.trace path pre (fun reach _ _ live => same reach live)
  · intro path
    induction path generalizing k with
    | nil => exact .nil
    | cons edge _ ih =>
      have first := OracleTransport.fire edge compareRequests (fun _ _ live => (same pre live).symm)
      exact .cons first (ih (pre.snoc ⟨_,first⟩))

theorem steps_iff (sound : Sound q) (ct : t.Closed) (cover : Covers q v A t) (rem : Paired) :
    Steps (RefStep compareRequests) k (refInit A t) r ↔
      Steps (RefStep (SourceWindowExtension.reference q v rem)) k (refInit A t) r := by
  have swap := fun {fs : List Frame} => trace_iff (fs := fs) (u := r) sound ct cover (.nil (s := refInit A t)) rem
  constructor <;> intro pre <;> obtain ⟨fs,path,rfl⟩ := pre.labels
  · exact (swap.mp path).steps
  · exact (swap.mpr path).steps

/-- One checked horizon suffices to exchange the two references on every
    suffix fitting inside it, without assuming global coverage of the input. -/
theorem prefix_trace_iff (sound : Sound q) (ct : t.Closed) (ok : auditPrefix q v m horizon A t = true)
    (rem : Paired) (pre : Steps (RefStep compareRequests) k (refInit A t) r) (fits : k + fs.length ≤ horizon) :
    Trace (RefFire compareRequests) fs r u ↔ Trace (RefFire (SourceWindowExtension.reference q v rem)) fs r u := by
  classical
  have same {i s p j} (len : i < horizon) (reach : Steps (RefStep compareRequests) i (refInit A t) s)
      (live : HistoryOracle.LiveFan s p j) : SourceWindowExtension.reference q v rem s p j = compareRequests s p j := by
    have hit := NativeUniformBudget.checkPrefix_iff.mp ok len reach live
    rw [SourceWindowExtension.at_fan sound v rem ct reach live,(finite_iff _).mp ⟨m,hit⟩]
    rfl
  induction fs generalizing k r u with
  | nil => exact ⟨fun h => by cases h; exact .nil,fun h => by cases h; exact .nil⟩
  | cons f fs ih =>
    simp only [List.length_cons] at fits
    have now : k < horizon := by omega
    have left : k+1+fs.length ≤ horizon := by omega
    constructor <;> intro path <;> cases path with
    | cons edge tail =>
      first
      | exact .cons (OracleTransport.fire edge _ (fun _ _ live => same now pre live))
          ((ih (pre.snoc ⟨_,edge⟩) left).mp tail)
      | have native := OracleTransport.fire edge compareRequests (fun _ _ live => (same now pre live).symm)
        exact .cons native ((ih (pre.snoc ⟨_,native⟩) left).mpr tail)

/-- The horizon counts physical interactions including garbage. A single
    lifted endpoint works for every public completion and every read depth. -/
theorem physical_prefix (sound : Sound q) (ct : t.Closed) (ok : auditPrefix q v m horizon A t = true)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target)
    (fits : k + cs.length ≤ horizon) :
    ∃ fs u, cs = fs.map GroupedReferenceProjection.charge ∧
      (∀ rem, Trace (RefFire (SourceWindowExtension.reference q v rem)) fs r u) ∧
      (∀ depth, AmbientCopyObservation.atFuel (graphOf (FrontCopyReplay.decode u)) depth =
        AmbientCopyObservation.atFuel target depth) ∧
      ∀ term, AmbientCopySpec.reference.denotes u term ↔ AmbientCopySpec.physical target term := by
  obtain ⟨fs,u,native,paid,rep,_⟩ := FrontCopyPrefixRead.lift ct pre path
  refine ⟨fs,u,paid,fun rem => (prefix_trace_iff sound ct ok rem pre ?_).mp native,
    fun _ => congrArg (fun graph => AmbientCopyObservation.atFuel graph _) rep,fun _ => rep ▸ Iff.rfl⟩
  simpa [paid] using fits

/-- Form of the public specification that asks for finite certificates on
    every bounded native horizon, including for diverging inputs. -/
theorem meets_of_horizons (sound : Sound q) (v : Observers) (rem : Paired)
    (certs : ∀ {t}, t.Closed → ∀ A h, ∃ m, auditPrefix q v m h A t = true) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm)
      (FanBindingSearch.extend (ForkChildReference.extend (ForkOperandReplay.extend (SourceWindowExtension.extend q rem))))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (SourceWindowExtension.reference q v rem)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ SpreadCopyCompletion.Remaining :=
  SourceWindowExtension.meets_of_windows sound v rem
    (fun ct A => (covers_iff_horizons sound ct).mpr (certs ct A))

end S8S10.PortOrigin.FinitePublicCoverage
