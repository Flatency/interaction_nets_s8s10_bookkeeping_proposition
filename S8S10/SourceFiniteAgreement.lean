import S8S10.StructuralReferenceSchedules

namespace S8S10.PortOrigin.SourceFiniteAgreement

open Schedule (Trace Steps Unlabelled)
open SourceTableSemantics (Reader Fires)
open ReachableSourceReference (Represents closedInputs)
open StructuralReferenceSchedules (FiniteAgreement)
open LampingProjection (LampingResult)

/-- Check accepted finite schedules starting at the same compiled input.
    No oracle or physical machine appears here. The two residual endpoints
    need not have equal incidental histories or equal allocation names. -/
def At (initial : RefState) (E : RefState → Frame → RefState → Prop) : Prop :=
  ∀ {n s}, Steps (Unlabelled E) n initial s →
    ∀ {xs ys r u}, Trace E xs s r → Trace E ys s u →
      ∃ fs hs v w, Trace E fs r v ∧ Trace E hs u w ∧
        ((xs ++ fs).map Frame.action).Perm ((ys ++ hs).map Frame.action) ∧
        (fs.map Frame.action).Sublist (ys.map Frame.action) ∧ (hs.map Frame.action).Sublist (xs.map Frame.action)

def Law (R : Reader) := ∀ {t : Term}, t.Closed → ∀ A, At (refInit A t) (Fires R t)

private theorem appendSteps {D : RefState → Frame → RefState → Prop} (pre : Steps (Unlabelled D) k initial s)
    (tail : Trace D fs s r) : ∃ n, Steps (Unlabelled D) n initial r := by
  obtain ⟨_,tr,_⟩ := pre.labels
  exact ⟨_,(tr.append tail).steps⟩

theorem at_congr {E D : RefState → Frame → RefState → Prop} (same : SourceAllowedRuns.AgreesFrom initial E D) :
    At initial E ↔ At initial D := by
  constructor
  · intro law n s pre xs ys r u l h
    obtain ⟨_,rp⟩ := appendSteps pre l
    obtain ⟨_,up⟩ := appendSteps pre h
    obtain ⟨fs,hs,v,w,lt,rt,rest⟩ := law (same.prefixes.mpr pre) ((same.traces pre).mpr l) ((same.traces pre).mpr h)
    exact ⟨fs,hs,v,w,(same.traces rp).mp lt,(same.traces up).mp rt,rest⟩
  · intro law n s pre xs ys r u l h
    have past := same.prefixes.mp pre
    have left := (same.traces past).mp l
    have right := (same.traces past).mp h
    obtain ⟨_,rp⟩ := appendSteps past left
    obtain ⟨_,up⟩ := appendSteps past right
    obtain ⟨fs,hs,v,w,lt,rt,rest⟩ := law past left right
    exact ⟨fs,hs,v,w,(same.traces rp).mpr lt,(same.traces up).mpr rt,rest⟩

theorem steps_exact (rep : Represents R closedInputs o) (ct : t.Closed) (A : Placement) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires R t) (RefFire o) := by
  intro k s pre f u
  have law (p n) (live : HistoryOracle.LiveFan s p n) (d : Bool) :
      SourceTableSemantics.Justifies R t s p n d ↔ o s p n = d :=
    (VisibleTerminalReference.Mode.policy_iff (R := R) (o := o) .exact).mp rep ct pre live d
  constructor
  · rintro ⟨⟨_,edge⟩,ok⟩
    exact SourcePrefixReplay.switch_step edge (fun b hit => (law _ _ (SourcePrefixReplay.fan_active edge hit) b).mp (ok b hit))
  · intro edge
    exact SourceTableSemantics.of_justified edge (fun b hit =>
      (law _ _ (SourcePrefixReplay.fan_active edge hit) b).mpr (SourceTableReference.recorded edge hit))

/-- For exact representation, the finite condition can be established or
    refuted entirely using the reference-independent source reader. -/
theorem law_iff (rep : Represents R closedInputs o) : Law R ↔ FiniteAgreement o := by
  constructor
  · intro law t A n s ct pre
    exact (at_congr (steps_exact rep ct A)).mp (law ct A) pre
  · intro law t ct A
    apply (at_congr (steps_exact rep ct A)).mpr
    exact fun pre => law ct pre

/-- Together with exact representation and the source-side finite check,
    agreement of visible terminal values remains the only condition here
    that quantifies across *different* terminating orders. The existential
    root reader still sees only the declared reference view. -/
theorem reference_iff (R : Reader) (o : Oracle) (view : RefState → V)
    (rep : Represents R closedInputs o) (law : Law R) :
    (∃ read : VisibleTerminalReference.Reading V, ReferenceAdequate (SourceTableReference.paired R) o (read.observe view)) ↔
      VisibleTerminalReference.Separates view o ∧
      (∀ {t}, t.Closed → ∀ A fuel r, ReferenceDriver.finish? o fuel (refInit A t) = some r → ∃ v, LampingResult t v) ∧
      (∀ {t v}, t.Closed → LampingResult t v → ∃ fuel r, ReferenceDriver.finish? o fuel (refInit allLAPP t) = some r) := by
  rw [VisibleTerminalReference.public_exact rep view,← FiniteAgreement.normalization ((law_iff rep).mp law)]
  exact ⟨fun ⟨norm,sep,done_⟩ => ⟨sep,norm,done_⟩,fun ⟨sep,norm,done_⟩ => ⟨norm,sep,done_⟩⟩

theorem necessary (rep : Represents R closedInputs o) (structural : PhysicalAddressReadback.Structural o B I) :
    Law R := (law_iff rep).mpr (StructuralReferenceSchedules.necessary structural)

/-- An exact source reader already proved compatible with the producer
    comparison passes the finite test. The proof reuses an existing
    structural simulation only for its scheduling theorem. Its known
    readback failures have no bearing on this particular implication. -/
theorem of_compatible (ok : SourceTableSemantics.Compatible R) (rep : Represents R closedInputs o) : Law R := by
  let cmp := FrontCopyFanHistory.compareRequests
  have joined : FiniteAgreement cmp :=
    FiniteAgreement.of_refinement FrontCopyFanRefinement.refinement
  apply (law_iff rep).mpr
  intro t A n s ct pre
  have same : SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire cmp) (RefFire o) := by
    intro k r reached f u
    obtain ⟨xs,tr,_⟩ := reached.labels
    have sourced := (rep ct xs r).mp tr
    have compared := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp sourced).1
    have eq (p n) (live : HistoryOracle.LiveFan r p n) : cmp r p n = o r p n := by
      have decide := (ReachableSourceReference.represents_iff.mp rep) ⟨A,t,ct,xs,r,p,n,sourced,live⟩ (o r p n)
      obtain ⟨_,_,rows,choice⟩ := decide.mpr rfl
      exact ok.agrees ct compared.steps rows choice
    constructor
    · intro fire
      exact SourcePrefixReplay.switch_step fire (fun b h =>
        (eq _ _ (SourcePrefixReplay.fan_active fire h)).symm.trans (SourceTableReference.recorded fire h))
    · intro fire
      exact SourcePrefixReplay.switch_step fire (fun b h =>
        (eq _ _ (SourcePrefixReplay.fan_active fire h)).trans (SourceTableReference.recorded fire h))
  intro xs ys r u l h
  exact (at_congr same).mp (fun past => joined ct past) pre l h

end S8S10.PortOrigin.SourceFiniteAgreement
