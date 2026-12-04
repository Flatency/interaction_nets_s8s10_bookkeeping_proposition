import S8S10.NativeResidualBetaIdentity
import S8S10.NativePrefixPublicRead
import S8S10.FiniteNativeReplay

namespace S8S10.PortOrigin.NativeResidualBeta

open Schedule (Trace Steps Terminal)
open LampingReferenceTraces (AnyFire)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)

/-- Inspect the lambda body and binder on the actual pre-net of this frame. -/
def directIdentity (f : Frame) : Bool :=
  f.action == ⟨.lam,.app,none⟩ &&
    Readback.mate f.before (.port f.positiveId 1) == some (.port f.positiveId 2)

theorem directIdentity_iff (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s) :
    directIdentity f = true ↔
      f.action = ⟨.lam,.app,none⟩ ∧ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
  have graph : f.before = r.net := by cases fire; rfl
  simp only [directIdentity,graph,Bool.and_eq_true,beq_iff_eq]
  exact and_congr_right' ⟨PassiveReadNormal.mate_wire,ReadbackSockets.mate_of_wire (.of_wellFormed wf)⟩

/-- Any finite interleaving of direct identity beta, demand propagation, and
    erasure on a shared residual carries every starting root read to a source
    beta reduct. Fan choices in its prior history are unrestricted. -/
theorem root_trace (wf : r.net.WellFormed nativeSignature bd) (run : Trace AnyFire fs r s)
    (allowed : ∀ f ∈ fs, directIdentity f = true ∨ RetainedRootTransport.preservesRoot f.action = true)
    (read : DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ DemandTransparentRead.ReadsRoot s.net w := by
  induction run generalizing v with
  | nil => exact ⟨0,v,.nil,read⟩
  | @cons r f u fs s one _ ih =>
    obtain ⟨o,fire⟩ := one
    have tail := fun a (m : a ∈ fs) => allowed a (.tail _ m)
    rcases allowed f (.head _) with cut | keeps
    · obtain ⟨beta,body⟩ := (directIdentity_iff wf fire).mp cut
      obtain ⟨k,old⟩ := read
      obtain ⟨w,n,_,step,next⟩ := identity_at wf fire beta body (e := .pin 0) trivial old
      obtain ⟨m,z,more,last⟩ := ih (fire.wellFormed wf) tail ⟨k,next⟩
      exact ⟨n+m,z,append_steps step more,last⟩
    · have next := (RetainedRootTransport.trace_roots wf (.cons fire .nil)
        (fun a h => List.mem_singleton.mp h ▸ keeps)).mp read
      exact ih (fire.wellFormed wf) tail next

/-- The first physical beta may have any lambda body and any source position.
    All later direct identity betas act on actual residuals and may share
    their unfolded occurrences. At a true halt the resulting source path
    supplies the normal form read from the retained public graph. -/
theorem after_first (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (before : ∀ a ∈ fs, a.action ≠ ⟨.lam,.app,none⟩) (fire : RefFire o r f u)
    (beta : f.action = ⟨.lam,.app,none⟩) (tail : Trace AnyFire gs u z)
    (allowed : ∀ a ∈ gs, directIdentity a = true ∨ RetainedRootTransport.preservesRoot a.action = true) :
    ∃ p reduct n w, FiniteSourceHistory.step (FiniteSourceHistory.initial t) p = some reduct ∧
      Steps Term.Beta n reduct.erase w ∧ t.Reduces w ∧
      (∀ v, DemandTransparentRead.ReadsRoot z.net v ↔ v = w) ∧
      (∀ v, reading.denotes (retained z) v ↔ v = w) ∧
      (ReferenceCertificate.stopped z.net = true → t.NormalFormOf w ∧ projects t (retained z)) := by
  obtain ⟨p,_,red,_,_,marked,reads,_⟩ := NativeBetaSubstitution.first_beta_readback ct pre before fire beta
  have start := pre.steps.snoc (show RefStep o r u from ⟨f,fire⟩)
  obtain ⟨n,w,steps,atRoot⟩ := root_trace (reference_compiled_wellFormed ct start) tail allowed ((reads _).mpr rfl)
  have source : t.Beta red.erase := by
    simpa only [FiniteSourceHistory.initial_erase] using FiniteSourceHistory.step_beta marked
  have reached := (LampingReferenceTraces.forget pre).append (.cons (show AnyFire r f u from ⟨o,fire⟩) tail)
  obtain ⟨q,all⟩ := FiniteNativeReplay.raw_iff.mp reached
  have path := Term.Reduces.step source (reduces steps)
  have publicRead := NativePrefixPublicRead.ordinary ct all.steps atRoot
  refine ⟨p,red,n,w,marked,steps,path,
    fun _ => ⟨fun h => h.unique atRoot,fun eq => eq ▸ atRoot⟩,
    fun _ => ⟨fun h => reading.unique h publicRead,fun eq => eq ▸ publicRead⟩,?_⟩
  intro stopped
  have stop := (ReferenceCertificate.stopped_iff q z).mp stopped
  have nf : t.NormalFormOf w := ⟨path,DemandPhase.terminal_normal ct all.steps stop
    ((DemandTransparentTerminal.terminal_iff ct all.steps stop).mp atRoot)⟩
  exact ⟨nf,(NativePrefixPublicRead.projects_iff_normalForm ct all.steps atRoot).mpr nf⟩

end S8S10.PortOrigin.NativeResidualBeta
