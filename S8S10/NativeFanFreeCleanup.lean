import S8S10.NativeFrozenCleanup
import S8S10.LampingCommCriterion

namespace S8S10.PortOrigin.NativeFanFreeCleanup

open Schedule (Trace Steps Unlabelled MaximalRun)
open SourceTableSemantics (Reader Fires)
open ReachableSourceReference (FrozenHalt ExpansionClosed)
open LampingReferenceTraces (AnyFire)

/-- Every oracle and every partial source reader allow the same labelled
    firings from a fan-free residual, at all subsequent states. -/
theorem schedules (free : FanFree r.net) (R : Reader) (t : Term) (o : Oracle) :
    SourceAllowedRuns.AgreesFrom r (Fires R t) (RefFire o) := by
  intro k s pre f u
  obtain ⟨_,tr,_⟩ := pre.labels
  have current := (FanFree.trace free tr).1
  constructor
  · rintro ⟨⟨_,raw⟩,_⟩
    exact FixedReference.switch_nonfan raw (FanFree.fire current raw).2 o
  · intro raw
    exact SourceTableSemantics.of_justified raw (fun _ h => by
      rw [(FanFree.fire current raw).2] at h
      contradiction)

/-- Every finite raw suffix pays at least one unit of the current
    demand-phase potential per firing. The total bound uses the residual's
    own inventory, independently of any earlier copies or COMM steps. -/
theorem prefix_bound (wf : r.net.WellFormed nativeSignature bd) (phase : DemandPhase.Coloring r.net)
    (free : FanFree r.net) (suffix : Trace AnyFire fs r s) :
    (∃ next : DemandPhase.Coloring s.net, AffinePotential.potential next + fs.length ≤ AffinePotential.potential phase) ∧
      fs.length ≤ 6 * r.net.nodes.length := by
  have tr := FiniteNativeReplay.raw suffix
  obtain ⟨next,cost⟩ := AffinePotential.along tr phase (ReachableNodeIds.of_wellFormed wf) (ReachableSlots.of_wf wf)
  rw [AffinePotential.affine_no_copies free tr,Nat.mul_zero,Nat.add_zero] at cost
  have le := AffinePotential.potential_le phase
  exact ⟨⟨next,cost⟩,by omega⟩

/-- The driver supplies a single whole-net terminal history. Its frames can be
    replayed under every reader and oracle, even if the prefix that reached
    the starting state depended on particular fan reports. -/
theorem finish (wf : r.net.WellFormed nativeSignature bd) (colored : DemandPhase.Colored r.net)
    (free : FanFree r.net) :
    ∃ fs z, ReferenceDriver.finish? (FixedReference.oracle false) (6 * r.net.nodes.length) r = some z ∧
      fs.length ≤ 6 * r.net.nodes.length ∧ ReferenceCertificate.stopped z.net = true ∧
      (∀ o, Trace (RefFire o) fs r z) ∧ ∀ R t, Trace (Fires R t) fs r z := by
  obtain ⟨phase⟩ := colored
  obtain ⟨z,driver⟩ := ReferenceDriver.finish_of_bound (o := FixedReference.oracle false) (r := r)
    (k := 6 * r.net.nodes.length) (fun n s path => by
      obtain ⟨xs,tr,rfl⟩ := path.labels
      exact (prefix_bound wf phase free (LampingReferenceTraces.forget tr)).2)
  obtain ⟨⟨n,limit,path⟩,stop⟩ := ReferenceDriver.sound driver
  obtain ⟨fs,tr,size⟩ := path.labels
  exact ⟨fs,z,driver,size ▸ limit,(ReferenceCertificate.stopped_iff ..).mpr stop,
    fun o => (FanFree.trace_iff free _ o).mp tr,fun _ _ => FrozenExpansionTransfer.report_trace tr (FanFree.trace free tr).2⟩

/-- All maximal strict schedules have exactly the driver's length, the same
    entire terminal graph up to presentation, and the same multiset of actions.
    The initial raw trace may use different oracles for different events. -/
theorem reached_schedules (ct : t.Closed) (pre : Trace AnyFire ps (refInit A t) r) (free : FanFree r.net) :
    ∃ fs z, ReferenceDriver.finish? (FixedReference.oracle false) (6 * r.net.nodes.length) r = some z ∧
      fs.length ≤ 6 * r.net.nodes.length ∧ (∀ R v, Trace (Fires R v) fs r z) ∧
      ReferenceCertificate.stopped z.net = true ∧
      ∀ R v out, MaximalRun (Unlabelled (Fires R v)) r out →
        ∃ gs u, out = some (fs.length,u) ∧ Trace (Fires R v) gs r u ∧ ReferenceCertificate.stopped u.net = true ∧
          graphOf u.net = graphOf z.net ∧ (fs.map Frame.action).Perm (gs.map Frame.action) := by
  have reached := (FiniteNativeReplay.raw pre).steps
  have wf := reference_compiled_wellFormed ct reached
  obtain ⟨fs,z,driver,bound,stopped,all,reports⟩ := finish wf (DemandPhase.reachable ct reached) free
  refine ⟨fs,z,driver,bound,reports,stopped,?_⟩
  intro R v out run
  let o := FixedReference.oracle false
  have ref := all o
  have native := (SourceAllowedRuns.AgreesFrom.maximal (schedules free R v o)).mp run
  obtain ⟨u,gs,eq,tr,same,perm⟩ := FanFreeDescent.maximal wf ref
    ((ReferenceCertificate.stopped_iff o z).mp stopped) (FanFree.trace free ref).2 native
  have stop : ReferenceCertificate.stopped u.net = true := by
    rw [eq] at native
    cases native with
    | finite _ halt => exact (ReferenceCertificate.stopped_iff ..).mpr halt
  exact ⟨gs,u,eq,FrozenExpansionTransfer.report_trace tr (FanFree.trace free tr).2,stop,same,perm⟩

/-- A one-time scan of the entire residual, including disconnected components. -/
def front (g : Net Tag) : Bool :=
  NativeFrozenCleanup.onlyErasing g || g.nodes.all fun x => x.2 != .dupPos && x.2 != .dupNeg

theorem front_iff : front g = true ↔ ErasureRegion.OnlyErasing g ∨ FanFree g := by
  simp only [front,Bool.or_eq_true,NativeFrozenCleanup.onlyErasing_iff,List.all_eq_true,
    Bool.and_eq_true,bne_iff_ne]
  exact or_congr Iff.rfl ⟨fun h n t mem => h (n,t) mem,fun h ⟨n,t⟩ mem => h n t mem⟩

private theorem erase_frames (wf : r.net.WellFormed nativeSignature bd) (only : ErasureRegion.OnlyErasing r.net)
    (tr : Trace (RefFire o) fs r s) : ∀ f ∈ fs, f.action.pairing = none := by
  induction tr with
  | nil => simp
  | cons fire _ ih =>
    have tail := ih (fire.wellFormed wf) (ErasureRegion.preserve wf only fire)
    intro f m
    rcases List.mem_cons.mp m with rfl | later
    · cases fire with
      | fire live _ => rcases only _ _ _ _ live with rfl | rfl <;> simp [frameOf,actionOf]
    · exact tail f later

/-- A raw prefix without a paired fan decision can include beta steps and
    syntax copying. If it reaches either frontier, the *same* completed
    frame list and terminal state work for every oracle and partial reader. -/
theorem common_halt (ct : t.Closed) (pre : Trace AnyFire fs (refInit A t) r)
    (unpaired : ∀ f ∈ fs, f.action.pairing = none) (check : front r.net = true) :
    ∃ gs z, gs.length ≤ (if NativeFrozenCleanup.onlyErasing r.net then r.net.wires.length else 6 * r.net.nodes.length) ∧
      ReferenceCertificate.stopped z.net = true ∧ (∀ o, Trace (RefFire o) (fs ++ gs) (refInit A t) z) ∧
      ∀ R, Trace (Fires R t) (fs ++ gs) (refInit A t) z := by
  let o := FixedReference.oracle false
  have before := FixedReference.switch_trace (FiniteNativeReplay.raw pre) unpaired o
  have wf := reference_compiled_wellFormed ct before.steps
  have suffix : ∃ gs z, Trace (RefFire o) gs r z ∧ (∀ a ∈ gs, a.action.pairing = none) ∧
      gs.length ≤ (if NativeFrozenCleanup.onlyErasing r.net then r.net.wires.length else 6 * r.net.nodes.length) ∧
      ReferenceCertificate.stopped z.net = true := by
    by_cases yes : NativeFrozenCleanup.onlyErasing r.net = true
    · have erase := NativeFrozenCleanup.onlyErasing_iff.mp yes
      obtain ⟨z,driver⟩ := (ErasureRegion.terminates wf erase o).1
      obtain ⟨⟨_,le,path⟩,stop⟩ := ReferenceDriver.sound driver
      obtain ⟨gs,tr,rfl⟩ := path.labels
      exact ⟨gs,z,tr,erase_frames wf erase tr,by simpa [yes] using le,(ReferenceCertificate.stopped_iff ..).mpr stop⟩
    · have free := (front_iff.mp check).resolve_left (fun erase => yes (NativeFrozenCleanup.onlyErasing_iff.mpr erase))
      obtain ⟨gs,z,_,le,stop,all,_⟩ := finish wf (DemandPhase.reachable ct before.steps) free
      exact ⟨gs,z,all o,(FanFree.trace free (all o)).2,by simpa [yes] using le,stop⟩
  obtain ⟨gs,z,tr,off,le,stop⟩ := suffix
  have plain (a) (mem : a ∈ fs ++ gs) : a.action.pairing = none :=
    (List.mem_append.mp mem).elim (unpaired a) (off a)
  exact ⟨gs,z,le,stop,FixedReference.switch_trace (before.append tr) plain,
    fun _ => FrozenExpansionTransfer.report_trace (before.append tr) plain⟩

/-- A closed conservative compilation halts exactly when it reaches an
    eraser-only or entirely fan-free residual under the chosen partial reader. -/
theorem frozen_halt_iff (R : Reader) (ct : t.Closed) :
    FrozenHalt R t ↔ ∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧ front r.net = true := by
  constructor
  · intro stop
    obtain ⟨fs,r,path,yes⟩ := (NativeFrozenCleanup.frozen_halt_iff R ct).mp stop
    exact ⟨fs,r,path,front_iff.mpr (.inl (NativeFrozenCleanup.onlyErasing_iff.mp yes))⟩
  · rintro ⟨fs,r,path,check⟩
    rcases front_iff.mp check with erase | free
    · exact (NativeFrozenCleanup.frozen_halt_iff R ct).mpr ⟨fs,r,path,NativeFrozenCleanup.onlyErasing_iff.mpr erase⟩
    · obtain ⟨gs,z,_,_,all,stop,_⟩ := reached_schedules ct (FiniteNativeReplay.forgetReader path) free
      exact ⟨fs ++ gs,z,path.append (all R t),stop⟩

/-- In a raw witness only the fan commitments before the frontier need
    source tables. The subsequent halting trace is supplied by the machine. -/
theorem commitments_iff (R : Reader) (ct : t.Closed) :
    FrozenHalt R t ↔ ∃ fs r, Trace AnyFire fs (refInit allLAPP t) r ∧ front r.net = true ∧
      SourceTableSemantics.Explained R t (refInit allLAPP t) fs := by
  rw [frozen_halt_iff R ct]
  constructor
  · rintro ⟨fs,r,run,check⟩
    exact ⟨fs,r,FiniteNativeReplay.forgetReader run,check,SourceReportSchedules.explained run⟩
  · rintro ⟨fs,r,run,check,reports⟩
    exact ⟨fs,r,SourceTableSemantics.realize (FiniteNativeReplay.raw run) reports,check⟩

/-- For inverse selected beta, affine inputs start fan-free. Previously
    discharged source fragments also require no new reduction argument. -/
theorem expansion_iff (R : Reader) :
    ExpansionClosed R ↔ ∀ {t u : Term}, t.Closed → ¬ t.Affine → ¬ LampingCommCriterion.Covered t →
      t.nextBeta = some u → (∃ gs s, Trace (Fires R u) gs (refInit allLAPP u) s ∧ front s.net = true) →
      ∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧ front r.net = true := by
  constructor
  · intro all t u ct _ _ step pre
    exact (frozen_halt_iff R ct).mp (all ct step ((frozen_halt_iff R ((Term.nextBeta_sound step).scoped ct)).mpr pre))
  · intro remaining t u ct step stop
    by_cases affine : t.Affine
    · exact (frozen_halt_iff R ct).mpr ⟨[],_,.nil,front_iff.mpr (.inr (affine.fanFree allLAPP))⟩
    by_cases known : LampingCommCriterion.Covered t
    · exact known.halt R
    · exact (frozen_halt_iff R ct).mpr (remaining ct affine known step
        ((frozen_halt_iff R ((Term.nextBeta_sound step).scoped ct)).mp stop))

end S8S10.PortOrigin.NativeFanFreeCleanup
