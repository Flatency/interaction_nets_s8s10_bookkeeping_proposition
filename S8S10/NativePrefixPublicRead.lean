import S8S10.NativeRootReadProjection
import S8S10.NativeRetainedFanNames
import S8S10.NativeBetaSubstitution
import S8S10.NormalInputReadback

namespace S8S10.PortOrigin.NativePrefixPublicRead

open LampingReadbackConstruction
open RootComponentProjection (part rows_live)
open NativeRetainedFanNames (labelKey)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open Schedule (Steps Trace Terminal)

theorem component_eq (r : RefState) : componentOf (retained r) = part r.net (labelKey r) :=
  NativeRetainedFanNames.component_eq r

/-- On every actual finite native prefix, both executable checks pass:
    the root component pairs its sockets and each retained fan has a key
    derived from its actual producer history. -/
theorem accepts (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    (translate (retained r)).isSome := by
  have wf := reference_compiled_wellFormed closed pre
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have named : namedFans (part r.net (labelKey r)) = true := by
    apply List.all_eq_true.mpr
    intro row mem
    obtain ⟨i,a,live,_,_,lab⟩ := rows_live reg (labelKey r) mem
    simp only [lab,Option.any_some]
    by_cases fan : SoleFanAncestry.Fan a
    · exact Bool.or_eq_true_iff.mpr (.inr (NativeRetainedFanNames.named closed pre live fan))
    · have no : nativeFan a = false := by simpa [nativeFan,SoleFanAncestry.Fan] using fan
      simp [no]
  simp [translate,component_eq,named,Component.translate,RootComponentProjection.checked wf]

/-- The graph-only public reader executes an ordinary finite read at any
    reachable checkpoint. Neither the source nor a normal form is an input
    of that reader. -/
theorem ordinary (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (raw : DemandTransparentRead.ReadsRoot r.net v) : reading.denotes (retained r) v := by
  obtain ⟨fuel,run⟩ := raw
  apply NativeOrdinaryComponentRead.public_read _ (accepts closed pre)
  rw [component_eq]
  exact (NativeRootReadProjection.readAt (reference_compiled_wellFormed closed pre) (labelKey r)
    fuel [] (e := .pin 0) rfl).trans run

/-- For a checkpoint already readable by ordinary syntax, the public
    projection obligation reduces exactly to the source reduct being normal
    and reachable. A different scope assignment cannot give another value. -/
theorem projects_iff_normalForm (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (raw : DemandTransparentRead.ReadsRoot r.net v) : projects t (retained r) ↔ t.NormalFormOf v := by
  have seen := ordinary closed pre raw
  rw [ScopedReferenceReading.projects_iff closed]
  exact ⟨fun ⟨_,out,nf⟩ => reading.unique out seen ▸ nf,fun nf => ⟨v,seen,nf⟩⟩

/-- At a whole-net halt, the NFRC phase already supplies normality for
    ordinary reads. The remaining source fact here is just beta conversion. -/
theorem ordinary_halt_iff_conversion (closed : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (stop : Terminal (RefStep o) r) (read : ReadsRoot r.net v) :
    projects t (retained r) ↔ Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  rw [projects_iff_normalForm closed pre ((DemandTransparentTerminal.terminal_iff closed pre stop).mpr read),
      ← DemandPhase.certificate_iff_conversion closed pre stop read,ReferenceCertificate.exists_check_iff closed pre]
  exact ⟨fun nf => ⟨stop,read,nf⟩,fun h => h.2.2⟩

/-- Split the existing terminal clause using a native observation alone.
    Ordinary terminals need source beta conversion. The remaining terminals
    retain the full scoped projection, including reads through positive fans. -/
theorem terminal_clause_iff (D : CompleteKeyReference.Reports) :
    (∀ {A t fs r}, t.Closed → CompleteKeySpecification.Halt D A t fs r → projects t (retained r)) ↔
      (∀ {A t fs r v}, t.Closed → CompleteKeySpecification.Halt D A t fs r →
        ReadsRoot r.net v → Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {A t fs r}, t.Closed → CompleteKeySpecification.Halt D A t fs r →
        (¬ ∃ v, ReadsRoot r.net v) → projects t (retained r)) := by
  constructor
  · intro projectsAll
    refine ⟨?_,fun ct halt _ => projectsAll ct halt⟩
    intro A t fs r v ct halt seen
    obtain ⟨o,path⟩ := FiniteNativeReplay.fixed halt.1
    exact (ordinary_halt_iff_conversion ct path.steps ((ref_terminal_iff o r).mpr halt.2) seen).mp (projectsAll ct halt)
  · rintro ⟨ordinaryCases,otherCases⟩ A t fs r ct halt
    by_cases raw : ∃ v, ReadsRoot r.net v
    · obtain ⟨v,seen⟩ := raw
      obtain ⟨o,path⟩ := FiniteNativeReplay.fixed halt.1
      exact (ordinary_halt_iff_conversion ct path.steps ((ref_terminal_iff o r).mpr halt.2) seen).mpr
        (ordinaryCases ct halt seen)
    · exact otherCases ct halt raw

/-- At all prefixes from a closed normal source, every placement and every
    native scheduler has the same unique public read. -/
theorem normal_prefix (closed : t.Closed) (normal : t.normal = true) (pre : Steps (RefStep o) k (refInit A t) r) :
    projects t (retained r) ∧ ∀ v, reading.denotes (retained r) v ↔ v = t := by
  have raw := (NormalInputReadback.prefix_iff closed normal pre).mpr rfl
  have seen := ordinary closed pre raw
  exact ⟨(projects_iff_normalForm closed pre raw).mpr ⟨.refl _,normal⟩,fun _ =>
    ⟨fun out => reading.unique out seen,fun eq => eq ▸ seen⟩⟩

theorem before_first_beta (closed : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (before : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) :
    ∀ v, reading.denotes (retained r) v ↔ v = t := by
  have raw := ((NativeFirstBetaProgress.before_beta closed pre before).2.2 _).mpr rfl
  have seen := ordinary closed pre.steps raw
  exact fun _ => ⟨fun out => reading.unique out seen,fun eq => eq ▸ seen⟩

/-- At the first physical beta in any context, the public graph has the
    unique read of the actual source contractum. It satisfies the terminal
    projection test exactly when that contractum is already normal. -/
theorem first_beta (closed : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (before : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (fire : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) :
    ∃ p tag reduct,
      CompiledSiteNames.seed A t (DemandSkeletonCuts.names r.past f.negativeId) tag = some (.site p .syntax) ∧
      FiniteSourceHistory.step (FiniteSourceHistory.initial t) p = some reduct ∧ t.Beta reduct.erase ∧
      (∀ v, reading.denotes (retained u) v ↔ v = reduct.erase) ∧
      (projects t (retained u) ↔ reduct.erase.normal = true) := by
  obtain ⟨p,tag,reduct,site,_,step,reads,_⟩ := NativeBetaSubstitution.first_beta_readback closed pre before fire beta
  have red : t.Beta reduct.erase := by simpa only [FiniteSourceHistory.initial_erase] using FiniteSourceHistory.step_beta step
  have path := pre.steps.snoc (show RefStep o r u from ⟨f,fire⟩)
  have raw := (reads _).mpr rfl
  have seen := ordinary closed path raw
  refine ⟨p,tag,reduct,site,step,red,fun _ => ⟨fun out => reading.unique out seen,fun eq => eq ▸ seen⟩,?_⟩
  rw [projects_iff_normalForm closed path raw]
  exact ⟨And.right,fun normal => ⟨.step red (.refl _),normal⟩⟩

/-- Administrative firings after the first beta preserve the public result.
    If this suffix halts, the original source has the displayed normal form;
    no normalization premise or assumed correct oracle appears here. -/
theorem after_first_beta (closed : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (before : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (fire : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) (tail : Trace (RefFire o) gs u z)
    (admin : ∀ a ∈ gs, AffineAdminPatch.shapePreserving a.action.positive a.action.negative = true) :
    ∃ p reduct, FiniteSourceHistory.step (FiniteSourceHistory.initial t) p = some reduct ∧
      (∀ v, reading.denotes (retained z) v ↔ v = reduct.erase) ∧
      (Terminal (RefStep o) z → projects t (retained z) ∧ t.NormalFormOf reduct.erase) := by
  obtain ⟨p,_,reduct,_,_,turn,values,_⟩ := NativeBetaSubstitution.first_beta_readback closed pre before fire beta
  have start := pre.steps.snoc (show RefStep o r u from ⟨f,fire⟩)
  have finish := (pre.append (.cons fire tail)).steps
  have raw := (DemandSkeletonTransport.read_iff tail (reference_compiled_wellFormed closed start) admin).mp ((values _).mpr rfl)
  have seen := ordinary closed finish raw
  refine ⟨p,reduct,turn,fun _ => ⟨fun out => reading.unique out seen,fun eq => eq ▸ seen⟩,fun stop => ?_⟩
  have red : t.Beta reduct.erase := by simpa only [FiniteSourceHistory.initial_erase] using FiniteSourceHistory.step_beta turn
  have nf : t.NormalFormOf reduct.erase := ⟨.step red (.refl _),
    DemandPhase.terminal_normal closed finish stop ((DemandTransparentTerminal.terminal_iff closed finish stop).mp raw)⟩
  exact ⟨(projects_iff_normalForm closed finish raw).mpr nf,nf⟩

end S8S10.PortOrigin.NativePrefixPublicRead
