import S8S10.ErasureDescent
import S8S10.FiniteNativeReplay
import S8S10.NativePrefixPublicRead
import S8S10.ReachableSourceReference
import S8S10.RetainedRootTransport

namespace S8S10.PortOrigin.NativeFrozenCleanup

open Schedule (Trace Steps Unlabelled Terminal MaximalRun)
open SourceTableSemantics (Reader Fires)
open ErasureRegion (OnlyErasing)
open ReachableSourceReference (FrozenHalt ExpansionClosed)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)

/-- Check every active pair, including pairs in components disconnected from the root. -/
def onlyErasing (g : Net Tag) : Bool :=
  (First.moves g).all fun m => m.a == .eraPos || m.b == .eraNeg

theorem onlyErasing_iff : onlyErasing g = true ↔ OnlyErasing g := by
  simp only [onlyErasing, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨fun h i j a b live => h ⟨i,j,a,b⟩ ((First.mem_moves ..).mpr live),
    fun h m mem => h _ _ _ _ ((First.mem_moves ..).mp mem)⟩

private theorem only_after (wf : r.net.WellFormed nativeSignature bd) (only : OnlyErasing r.net)
    (pre : Steps (RefStep o) n r s) : OnlyErasing s.net := by
  induction pre with
  | nil => exact only
  | cons first _ ih =>
    obtain ⟨f,edge⟩ := first
    exact ih (edge.wellFormed wf) (ErasureRegion.preserve wf only edge)

private theorem no_pairing (only : OnlyErasing r.net) (edge : RefFire o r f s) :
    f.action.pairing = none := by
  cases edge with
  | fire live _ =>
    rcases only _ _ _ _ live with rfl | rfl <;> simp [frameOf,actionOf]

/-- The finite-fuel root computation is unchanged along every reported erasure schedule. -/
theorem read_at_fuel (wf : r.net.WellFormed nativeSignature bd) (only : OnlyErasing r.net)
    (pre : Trace (Fires R t) fs r s) (fuel : Nat) :
    DemandTransparentRead.readAt s.net fuel [] (.pin 0) = DemandTransparentRead.readAt r.net fuel [] (.pin 0) := by
  induction pre with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨_,native⟩ := one.1
    exact (ih (native.wellFormed wf) (ErasureRegion.preserve wf only native)).trans
      (RetainedRootTransport.erase_at_fuel wf native
        (by cases native with | fire live _ => exact only _ _ _ _ live) fuel)

/-- A partial reader and any fixed oracle have the same individual firing choices
    throughout this suffix, with the same native frames and fresh node names. -/
theorem schedules (wf : r.net.WellFormed nativeSignature bd) (only : OnlyErasing r.net)
    (R : Reader) (t : Term) (o : Oracle) :
    SourceAllowedRuns.AgreesFrom r (Fires R t) (RefFire o) := by
  intro k s pre f z
  have current := only_after wf only pre
  constructor
  · rintro ⟨⟨_,fire⟩,_⟩
    exact FixedReference.switch_nonfan fire (no_pairing current fire) o
  · intro fire
    exact SourceTableSemantics.of_justified fire (fun _ h => by
      rw [no_pairing current fire] at h
      contradiction)

/-- Every maximal reported continuation halts on the whole net. Its length is
    the exact difference of wire counts, independently of the scheduler and reader. -/
theorem maximal (wf : r.net.WellFormed nativeSignature bd) (only : OnlyErasing r.net)
    (run : MaximalRun (Unlabelled (Fires R t)) r out) :
    ∃ fs z, out = some (fs.length,z) ∧ Trace (Fires R t) fs r z ∧ ReferenceCertificate.stopped z.net = true ∧
      z.net.wires.length + fs.length = r.net.wires.length ∧ fs.length ≤ r.net.wires.length := by
  let o := FixedReference.oracle false
  have native := (SourceAllowedRuns.AgreesFrom.maximal (schedules wf only R t o)).mp run
  cases native with
  | finite pre stop =>
    obtain ⟨fs,tr,rfl⟩ := pre.labels
    have balance := ErasureRegion.wire_balance wf only tr.steps
    exact ⟨fs,_,rfl,(SourceAllowedRuns.AgreesFrom.traces (schedules wf only R t o) .nil).mpr tr,
      (ReferenceCertificate.stopped_iff ..).mpr stop,balance,by omega⟩
  | infinite seq =>
    obtain ⟨_,_,eq,_,_⟩ := (ErasureRegion.terminates wf only o).2 _ (.infinite seq)
    cases eq

/-- After an arbitrary reported suffix prefix, the native driver with exactly as
    much fuel as there are remaining wires produces a reader-admitted completion. -/
theorem finish_suffix (wf : r.net.WellFormed nativeSignature bd) (only : OnlyErasing r.net)
    (pre : Trace (Fires R t) fs r s) (o : Oracle) :
    ∃ tail z, ReferenceDriver.finish? o s.net.wires.length s = some z ∧
      Trace (Fires R t) tail s z ∧ ReferenceCertificate.stopped z.net = true ∧
      z.net.wires.length + (fs ++ tail).length = r.net.wires.length := by
  have before := (SourceAllowedRuns.AgreesFrom.traces (schedules wf only R t o) .nil).mp pre
  have sWF := reference_wellFormed before.steps wf
  have sOnly := only_after wf only before.steps
  obtain ⟨z,driver⟩ := (ErasureRegion.terminates sWF sOnly o).1
  obtain ⟨⟨_,_,steps⟩,stop⟩ := ReferenceDriver.sound driver
  obtain ⟨tail,suffix,_⟩ := steps.labels
  have paid := ErasureRegion.wire_balance wf only (before.append suffix).steps
  exact ⟨tail,z,driver,(SourceAllowedRuns.AgreesFrom.traces (schedules sWF sOnly R t o) .nil).mpr suffix,
    (ReferenceCertificate.stopped_iff ..).mpr stop,paid⟩

private theorem only_of_stopped {r : RefState} (stop : ReferenceCertificate.stopped r.net = true) :
    OnlyErasing r.net := by
  have quiet := (ref_terminal_iff (FixedReference.oracle false) r).mp
    ((ReferenceCertificate.stopped_iff ..).mp stop)
  exact fun i j a b live => (quiet i j a b live).elim

/-- The same checkpoint criterion applies to a native oracle starting at any
    well-formed residual, with its current history intact. -/
theorem native_halt_iff (wf : r.net.WellFormed nativeSignature bd) (o : Oracle) :
    LampingFrozenCompleteness.Halts o r ↔ ∃ fs s, Trace (RefFire o) fs r s ∧ onlyErasing s.net = true := by
  constructor
  · rintro ⟨_,s,pre,stop⟩
    obtain ⟨fs,run,_⟩ := pre.labels
    exact ⟨fs,s,run,onlyErasing_iff.mpr (only_of_stopped ((ReferenceCertificate.stopped_iff ..).mpr stop))⟩
  · rintro ⟨fs,s,pre,only⟩
    obtain ⟨z,driver⟩ := (ErasureRegion.terminates (reference_wellFormed pre.steps wf) (onlyErasing_iff.mp only) o).1
    obtain ⟨⟨_,_,done_⟩,stop⟩ := ReferenceDriver.sound driver
    obtain ⟨tail,run,_⟩ := done_.labels
    exact ⟨_,z,(pre.append run).steps,stop⟩

/-- The prefix can end with erasers still active. Closedness supplies the
    well-formedness of the compiled net and of its reported residual. -/
theorem frozen_halt_iff (R : Reader) (ct : t.Closed) :
    FrozenHalt R t ↔ ∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧ onlyErasing r.net = true := by
  constructor
  · rintro ⟨fs,r,pre,stop⟩
    exact ⟨fs,r,pre,onlyErasing_iff.mpr (only_of_stopped stop)⟩
  · rintro ⟨fs,r,pre,only⟩
    obtain ⟨_,raw⟩ := FiniteNativeReplay.fixed pre
    have wf := reference_compiled_wellFormed ct raw.steps
    obtain ⟨tail,z,_,run,stop,_⟩ := finish_suffix (R := R) (t := t) wf (onlyErasing_iff.mp only)
      .nil (FixedReference.oracle false)
    exact ⟨fs ++ tail,z,pre.append run,stop⟩

/-- An inverse selected beta step needs to preserve reachability of an eraser-only
    net in the two fresh compilations. This condition is equivalent to frozen expansion. -/
theorem expansion_iff (R : Reader) :
    ExpansionClosed R ↔ ∀ {t u : Term}, t.Closed → t.nextBeta = some u →
      (∃ fs r, Trace (Fires R u) fs (refInit allLAPP u) r ∧ onlyErasing r.net = true) →
      ∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧ onlyErasing r.net = true := by
  constructor <;> intro expand t u ct beta pre
  · exact (frozen_halt_iff R ct).mp (expand ct beta
      ((frozen_halt_iff R ((Term.nextBeta_sound beta).scoped ct)).mpr pre))
  · exact (frozen_halt_iff R ct).mpr (expand ct beta
      ((frozen_halt_iff R ((Term.nextBeta_sound beta).scoped ct)).mp pre))

/-- If a supplied trace from the first physical beta contains only root-preserving
    firings and its endpoint passes the eraser-only test, the marked contractum is
    the source normal form. Every remaining maximal reported schedule stops and
    its public graph reads exactly that contractum. -/
theorem first_beta (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (before : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (fire : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) (middle : Trace (RefFire o) gs u s)
    (preserves : ∀ a ∈ gs, RetainedRootTransport.preservesRoot a.action = true)
    (check : onlyErasing s.net = true) (R : Reader) :
    ∃ p reduct, FiniteSourceHistory.step (FiniteSourceHistory.initial t) p = some reduct ∧
      t.NormalFormOf reduct.erase ∧ projects t (retained s) ∧
      ∀ out, MaximalRun (Unlabelled (Fires R t)) s out →
        ∃ tail z, out = some (tail.length,z) ∧ Trace (Fires R t) tail s z ∧
          ReferenceCertificate.stopped z.net = true ∧ z.net.wires.length + tail.length = s.net.wires.length ∧
          projects t (retained z) ∧ ∀ v, reading.denotes (retained z) v ↔ v = reduct.erase := by
  obtain ⟨p,_,reduct,_,_,marked,values,_⟩ := NativeBetaSubstitution.first_beta_readback ct pre before fire beta
  have source : t.Beta reduct.erase := by
    simpa only [FiniteSourceHistory.initial_erase] using FiniteSourceHistory.step_beta marked
  have start := pre.steps.snoc (show RefStep o r u from ⟨f,fire⟩)
  have seen := (RetainedRootTransport.trace_roots (reference_compiled_wellFormed ct start) middle preserves).mp
    ((values _).mpr rfl)
  have reached := pre.append (.cons fire middle)
  have wf := reference_compiled_wellFormed ct reached.steps
  have only := onlyErasing_iff.mp check
  have result {tail z} (path : Trace (Fires R t) tail s z) (stop : ReferenceCertificate.stopped z.net = true) :
      t.NormalFormOf reduct.erase ∧ projects t (retained z) ∧
        ∀ v, reading.denotes (retained z) v ↔ v = reduct.erase := by
    have run := (SourceAllowedRuns.AgreesFrom.traces (schedules wf only R t o) .nil).mp path
    have whole := (reached.append run).steps
    have read : DemandTransparentRead.ReadsRoot z.net reduct.erase := by
      obtain ⟨fuel,atRoot⟩ := seen
      exact ⟨fuel,(read_at_fuel wf only path fuel).trans atRoot⟩
    have halt := (ReferenceCertificate.stopped_iff o z).mp stop
    have nf : t.NormalFormOf reduct.erase := ⟨.step source (.refl _),
      DemandPhase.terminal_normal ct whole halt ((DemandTransparentTerminal.terminal_iff ct whole halt).mp read)⟩
    have publicRead := NativePrefixPublicRead.ordinary ct whole read
    exact ⟨nf,(NativePrefixPublicRead.projects_iff_normalForm ct whole read).mpr nf,
      fun _ => ⟨fun h => reading.unique h publicRead,fun eq => eq ▸ publicRead⟩⟩
  obtain ⟨tail,z,_,witness,stop,_⟩ := finish_suffix (R := R) (t := t) wf only .nil o
  have nf := (result witness stop).1
  refine ⟨p,reduct,marked,nf,(NativePrefixPublicRead.projects_iff_normalForm ct reached.steps seen).mpr nf,?_⟩
  intro out schedule
  obtain ⟨more,endState,eq,run,halt,cost,_⟩ := maximal wf only schedule
  exact ⟨more,endState,eq,run,halt,cost,(result run halt).2⟩

private theorem no_fans (tr : Trace (RefFire o) fs r s)
    (preserves : ∀ f ∈ fs, RetainedRootTransport.preservesRoot f.action = true) :
    ∀ f ∈ fs, f.action.pairing = none := by
  induction tr with
  | nil => simp
  | @cons _ f _ fs _ edge _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | tail
    · have front := preserves a (.head _)
      cases edge with
      | @fire i j a b rhs live rule =>
        have apart : ¬ (a = .dupPos ∧ b = .dupNeg) := by
          rintro ⟨rfl,rfl⟩
          cases front
        simp [frameOf,actionOf,apart]
    · exact ih (fun g h => preserves g (.tail _ h)) a tail

/-- A physical witness for one oracle gives a frozen halt for every reader and
    every oracle. The first beta, the preceding demand firings and the certified
    middle segment never consult a fan table. -/
theorem first_beta_frozen (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit allLAPP t) r)
    (before : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (fire : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) (middle : Trace (RefFire o) gs u s)
    (preserves : ∀ a ∈ gs, RetainedRootTransport.preservesRoot a.action = true)
    (check : onlyErasing s.net = true) (R : Reader) (q : Oracle) :
    FrozenHalt R t ∧ LampingFrozenCompleteness.Halts q (refInit allLAPP t) := by
  have whole := pre.append (.cons fire middle)
  have plain (a) (m : a ∈ fs ++ f :: gs) : a.action.pairing = none := by
    rcases List.mem_append.mp m with beforeBeta | afterBeta
    · exact (ConservativeCopyBound.normal_action_restrictions ((NativeFirstBetaProgress.before_beta ct pre before).1 a beforeBeta)).2.1
    · rcases List.mem_cons.mp afterBeta with rfl | tail
      · exact congrArg Action.pairing beta
      · exact no_fans middle preserves a tail
  exact ⟨(frozen_halt_iff R ct).mpr ⟨_,s,FrozenExpansionTransfer.report_trace whole plain,check⟩,
    (native_halt_iff (r := refInit allLAPP t) (compileRoot_wellFormed _ _ ct) q).mpr
      ⟨_,s,FixedReference.switch_trace whole plain q,check⟩⟩

end S8S10.PortOrigin.NativeFrozenCleanup
