import S8S10.NativeCopyReadTrace
import S8S10.NativeResidualBetaTrace
import S8S10.NativeResidualBetaGarbage
import S8S10.NativeReferenceObligations

namespace S8S10.PortOrigin.NativeCheckpointCoverage

open Schedule (Trace Steps Terminal)
open NativeCopyReadTrace (beta lambdaCopy)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open NativeReferenceObligations (scopedResult reachesCleanup)
open CompleteKeySpecification (Halt Contract)
open CompleteKeyReference (Reports reader)

/-- After the first beta, any rule outside the root component is covered.
    Inside it, test the native rule and the two auxiliary lambda sockets. -/
def acceptsFrame (f : Frame) : Bool :=
  !((RootComponentProjection.names f.before).contains f.positiveId) ||
    (f.action != lambdaCopy && (f.action != beta || NativeResidualBeta.directIdentity f))

/-- The first physical beta can contract any body at any source position. -/
def covered : List Frame → Bool
  | [] => true
  | f :: fs => if f.action = beta then fs.all acceptsFrame else covered fs

/-- The two remaining actions are in the root component at the time of
    firing, and occur strictly after an earlier physical beta. -/
theorem uncovered_iff (fs : List Frame) : covered fs = false ↔
    ∃ pre first mid f post, fs = pre ++ first :: (mid ++ f :: post) ∧ first.action = beta ∧
      f.positiveId ∈ RootComponentProjection.names f.before ∧
      (f.action = lambdaCopy ∨ (f.action = beta ∧ NativeResidualBeta.directIdentity f = false)) := by
  have failFrame (f : Frame) : acceptsFrame f = false ↔ f.positiveId ∈ RootComponentProjection.names f.before ∧
      (f.action = lambdaCopy ∨ (f.action = beta ∧ NativeResidualBeta.directIdentity f = false)) := by
    by_cases copy : f.action = lambdaCopy <;> by_cases bet : f.action = beta <;>
      simp [acceptsFrame,copy,bet]
  have member (fs : List Frame) : fs.all acceptsFrame = false ↔ ∃ mid f post, fs = mid ++ f :: post ∧ acceptsFrame f = false := by
    constructor
    · intro bad
      obtain ⟨f,mem,no⟩ := List.all_eq_false.mp bad
      obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      exact ⟨l,f,r,eq,by simpa using no⟩
    · rintro ⟨mid,f,post,rfl,no⟩
      exact List.all_eq_false.mpr ⟨f,List.mem_append_right _ (.head _),by simp [no]⟩
  constructor
  · induction fs with
    | nil => simp [covered]
    | cons f fs ih =>
      intro no
      by_cases b : f.action = beta
      · obtain ⟨mid,g,post,eq,bad⟩ := (member fs).mp (by simpa [covered,b] using no)
        exact ⟨[],f,mid,g,post,by simp [eq],b,(failFrame g).mp bad⟩
      · obtain ⟨pre,first,mid,g,post,eq,rest⟩ := ih (by simpa [covered,b] using no)
        exact ⟨f :: pre,first,mid,g,post,by simp [eq],rest⟩
  · rintro ⟨pre,first,mid,f,post,rfl,b,off,bad⟩
    have no := (failFrame f).mpr ⟨off,bad⟩
    induction pre with
    | nil => simpa [covered,b] using (member _).mpr ⟨mid,f,post,rfl,no⟩
    | cons g pre ih =>
      by_cases firstBeta : g.action = beta
      · have mem : f ∈ pre ++ first :: (mid ++ f :: post) :=
          List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _)))
        have rest : (pre ++ first :: (mid ++ f :: post)).all acceptsFrame = false :=
          List.all_eq_false.mpr ⟨f,mem,by simp [no]⟩
        simpa [covered,firstBeta] using rest
      · simpa [covered,firstBeta] using ih

/-- A rewrite in disconnected garbage preserves the entire answer at every
    fuel, including failures, even though such interactions still cost a step. -/
theorem outside_at_fuel (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ RootComponentProjection.names r.net) (k : Nat) :
    DemandTransparentRead.readAt s.net k [] (.pin 0) = DemandTransparentRead.readAt r.net k [] (.pin 0) := by
  have comp := NativeResidualBetaGarbage.component wf fire off
  rw [NativePrefixPublicRead.component_eq,NativePrefixPublicRead.component_eq] at comp
  have src := NativeRootReadProjection.readAt wf (NativeRetainedFanNames.labelKey r) k [] (e := .pin 0) rfl
  have dst := NativeRootReadProjection.readAt (fire.wellFormed wf) (NativeRetainedFanNames.labelKey s) k [] (e := .pin 0) rfl
  change NativeOrdinaryComponentRead.readAt _ k [] (.pin 0) = _ at src dst
  rw [comp] at dst
  exact dst.symm.trans src

private theorem one (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (accepted : acceptsFrame f = true) (input : DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ DemandTransparentRead.ReadsRoot s.net w := by
  have graph : f.before = r.net := by cases fire; rfl
  rcases Bool.or_eq_true_iff.mp accepted with off | inside
  · have away : f.positiveId ∉ RootComponentProjection.names r.net := by simpa [graph] using off
    obtain ⟨k,hit⟩ := input
    exact ⟨0,v,.nil,k,(outside_at_fuel wf fire away k).trans hit⟩
  by_cases isBeta : f.action = beta
  · have direct : NativeResidualBeta.directIdentity f = true := by
      have right := (Bool.and_eq_true_iff.mp inside).2
      simpa [isBeta] using right
    obtain ⟨act,body⟩ := (NativeResidualBeta.directIdentity_iff wf fire).mp direct
    obtain ⟨k,hit⟩ := input
    obtain ⟨w,n,_,steps,next⟩ := NativeResidualBeta.identity_at wf fire act body (e := .pin 0) trivial hit
    exact ⟨n,w,steps,k,next⟩
  · have notCopy : f.action ≠ lambdaCopy := by
      rintro eq
      simp [eq] at inside
    exact ⟨0,v,.nil,NativeCopyReadTrace.step wf fire isBeta notCopy input⟩

private theorem after_beta (wf : r.net.WellFormed nativeSignature [pol]) (run : Trace (RefFire o) fs r z)
    (ok : fs.all acceptsFrame = true) (seen : DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ DemandTransparentRead.ReadsRoot z.net w := by
  induction run generalizing v with
  | nil => exact ⟨0,v,.nil,seen⟩
  | cons fire _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨n,u,first,now⟩ := one wf fire head seen
    obtain ⟨m,w,rest,last⟩ := ih (fire.wellFormed wf) tail now
    exact ⟨n+m,w,NativeResidualBeta.append_steps first rest,last⟩

private theorem from_prefix (ct : t.Closed) (pre : Trace (RefFire o) es (refInit A t) r)
    (noBeta : ∀ f ∈ es, f.action ≠ beta) (rest : Trace (RefFire o) gs r z) (ok : covered gs = true) :
    ∃ w, t.Reduces w ∧ DemandTransparentRead.ReadsRoot z.net w := by
  induction rest generalizing es with
  | nil => exact ⟨t,.refl _,((NativeFirstBetaProgress.before_beta ct pre noBeta).2.2 _).mpr rfl⟩
  | @cons r f u gs z fire tail ih =>
    by_cases isBeta : f.action = beta
    · obtain ⟨p,_,reduct,_,_,turn,values,_⟩ := NativeBetaSubstitution.first_beta_readback ct pre noBeta fire isBeta
      have start := pre.steps.snoc (show RefStep o r u from ⟨f,fire⟩)
      have allow : gs.all acceptsFrame = true := by simpa [covered,isBeta] using ok
      obtain ⟨_,w,steps,seen⟩ := after_beta (reference_compiled_wellFormed ct start) tail allow ((values _).mpr rfl)
      have src : t.Beta reduct.erase := by
        simpa only [FiniteSourceHistory.initial_erase] using FiniteSourceHistory.step_beta turn
      exact ⟨w,.step src (NativeResidualBeta.reduces steps),seen⟩
    · have free : ∀ a ∈ es ++ [f], a.action ≠ beta := by
        intro a m
        rcases List.mem_append.mp m with old | last
        · exact noBeta a old
        · exact List.mem_singleton.mp last ▸ isBeta
      exact ih (pre.append (.cons fire .nil)) free (by simpa [covered,isBeta] using ok)

/-- A finite run reconstructs an actual source beta path and determines
    the unique public observation. The check inspects only its native frames. -/
theorem finite_prefix (ct : t.Closed) (run : Trace (RefFire o) fs (refInit A t) z) (ok : covered fs = true) :
    ∃ w, t.Reduces w ∧ DemandTransparentRead.ReadsRoot z.net w ∧
      ∀ v, reading.denotes (retained z) v ↔ v = w := by
  obtain ⟨w,path,seen⟩ := from_prefix ct .nil (by simp) run ok
  have out := NativePrefixPublicRead.ordinary ct run.steps seen
  exact ⟨w,path,seen,fun _ => ⟨fun h => reading.unique h out,fun eq => eq ▸ out⟩⟩

/-- After a normal root read, every native action except lambda copying
    inside the root component preserves that read, including arbitrary beta. -/
theorem normal_tail (wf : r.net.WellFormed nativeSignature [pol]) (run : Trace (RefFire o) fs r z)
    (allowed : ∀ f ∈ fs, f.action = lambdaCopy → f.positiveId ∉ RootComponentProjection.names f.before)
    (normal : v.normal = true) (input : DemandTransparentRead.ReadsRoot r.net v) :
    DemandTransparentRead.ReadsRoot z.net v := by
  induction run with
  | nil => exact input
  | @cons r f u fs z fire _ ih =>
    apply ih (fire.wellFormed wf) (fun a h => allowed a (.tail _ h))
    by_cases isCopy : f.action = lambdaCopy
    · have graph : f.before = r.net := by cases fire; rfl
      have off := allowed f (.head _) isCopy
      obtain ⟨k,hit⟩ := input
      exact ⟨k,(outside_at_fuel wf fire (graph ▸ off) k).trans hit⟩
    · exact NativeCopyReadTrace.normal_trace wf (.cons fire .nil)
        (fun a m => List.mem_singleton.mp m ▸ isCopy) normal input

/-- Once a covered checkpoint actually reads a normal term, the source
    already reduces to it. Arbitrary later betas are allowed, even before
    whole-net halt and inside a component still connected to the root. -/
theorem normal_checkpoint (ct : t.Closed) (pre : Trace (RefFire o) es (refInit A t) r)
    (ok : covered es = true) (observed : DemandTransparentRead.ReadsRoot r.net v) (normal : v.normal = true)
    (tail : Trace (RefFire o) fs r z)
    (allowed : ∀ f ∈ fs, f.action = lambdaCopy → f.positiveId ∉ RootComponentProjection.names f.before) :
    t.NormalFormOf v ∧ DemandTransparentRead.ReadsRoot z.net v ∧ projects t (retained z) := by
  obtain ⟨_,red,seen,_⟩ := finite_prefix ct pre ok
  have nf : t.NormalFormOf v := ⟨seen.unique observed ▸ red,normal⟩
  have last := normal_tail (reference_compiled_wellFormed ct pre.steps) tail allowed normal observed
  exact ⟨nf,last,(NativePrefixPublicRead.projects_iff_normalForm ct (pre.append tail).steps last).mpr nf⟩

theorem halt (ct : t.Closed) (done_ : Halt D A t fs z) (ok : covered fs = true) :
    ∃ w, ReadsRoot z.net w ∧ t.NormalFormOf w ∧ projects t (retained z) := by
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w,red,raw,_⟩ := finite_prefix ct run ok
  have stop := (ref_terminal_iff o z).mpr done_.2
  have ordinary := (DemandTransparentTerminal.terminal_iff ct run.steps stop).mp raw
  have nf : t.NormalFormOf w := ⟨red,DemandPhase.terminal_normal ct run.steps stop ordinary⟩
  exact ⟨w,ordinary,nf,(NativePrefixPublicRead.projects_iff_normalForm ct run.steps raw).mpr nf⟩

/-- Independent schedules and placements can expose different intermediate
    terms. Their two public reads always have a common source beta reduct. -/
theorem reads_join (ct : t.Closed) (left : Trace (RefFire o) fs (refInit A t) r)
    (right : Trace (RefFire q) gs (refInit B t) s) (lhs : covered fs = true) (rhs : covered gs = true)
    (first : reading.denotes (retained r) v) (second : reading.denotes (retained s) w) :
    ∃ z, v.Reduces z ∧ w.Reduces z := by
  obtain ⟨_,red,_,obs⟩ := finite_prefix ct left lhs
  obtain ⟨_,other,_,view⟩ := finite_prefix ct right rhs
  exact ((obs _).mp first ▸ (view _).mp second ▸ red.confluent other)

/-- Whole-net halts on any two covered schedules give the identical
    de Bruijn term. Their oracle, report reader, and placement may differ. -/
theorem halts_agree (ct : t.Closed) (left : Halt D A t fs r) (right : Halt E B t gs s)
    (lhs : covered fs = true) (rhs : covered gs = true) :
    ∃ v, t.NormalFormOf v ∧ (∀ a, reading.denotes (retained r) a ↔ a = v) ∧
      (∀ a, reading.denotes (retained s) a ↔ a = v) := by
  obtain ⟨v,_,nf,pl⟩ := halt ct left lhs
  obtain ⟨w,_,other,pr⟩ := halt ct right rhs
  obtain ⟨a,readA,na⟩ := (ScopedReferenceReading.projects_iff ct).mp pl
  obtain ⟨b,readB,nb⟩ := (ScopedReferenceReading.projects_iff ct).mp pr
  have eqA := na.unique nf
  have eqB := nb.unique nf
  subst a; subst b
  exact ⟨v,nf,fun _ => ⟨fun h => reading.unique h readA,fun eq => eq ▸ readA⟩,
    fun _ => ⟨fun h => reading.unique h readB,fun eq => eq ▸ readB⟩⟩

/-- Only the two terminal obligations need further evidence on traces that
    fail the native coverage check. The site and standardization clauses are
    precisely the original public clauses. -/
theorem contract_iff (D : Reports) : Contract D (reading.observe retained) ↔
    LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
    (∀ {A t fs r v}, t.Closed → Halt D A t fs r → covered fs = false → ReadsRoot r.net v →
      Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
    (∀ {A t fs r}, t.Closed → Halt D A t fs r → covered fs = false → (¬ ∃ v, ReadsRoot r.net v) →
      scopedResult t (retained r)) ∧
    (∀ {t u}, t.Closed → t.nextBeta = some u → reachesCleanup (reader D) u → reachesCleanup (reader D) t) := by
  rw [NativeReferenceObligations.contract_iff]
  constructor
  · rintro ⟨sites,ordinary,scopes,expand⟩
    exact ⟨sites,fun ct hd _ raw => ordinary ct hd raw,fun ct hd _ miss => scopes ct hd miss,expand⟩
  · rintro ⟨sites,ordinary,scopes,expand⟩
    refine ⟨sites,?_,?_,expand⟩
    · intro A t fs r v ct hd raw
      cases test : covered fs with
      | false => exact ordinary ct hd test raw
      | true =>
        obtain ⟨_,_,_,proj⟩ := halt ct hd test
        obtain ⟨o,run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativePrefixPublicRead.ordinary_halt_iff_conversion ct run.steps
          ((ref_terminal_iff o _).mpr hd.2) raw).mp proj
    · intro A t fs r ct hd miss
      cases test : covered fs with
      | false => exact scopes ct hd test miss
      | true =>
        obtain ⟨w,seen,_⟩ := halt ct hd test
        exact (miss ⟨w,seen⟩).elim

end S8S10.PortOrigin.NativeCheckpointCoverage
