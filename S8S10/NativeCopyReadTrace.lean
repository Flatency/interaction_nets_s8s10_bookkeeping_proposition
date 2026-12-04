import S8S10.FrozenCopyRead
import S8S10.NativePrefixPublicRead
import S8S10.RetainedRootTransport

namespace S8S10.PortOrigin.NativeCopyReadTrace

open Schedule (Trace Steps Terminal)
open DemandTransparentRead (readAt)
open RetainedRootTransport (preservesRoot)

theorem copy_step (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f u)
    (pos : f.action.positive = .lapp) (neg : f.action.negative = .dupNeg) (fuel : Nat) :
    readAt u.net fuel [] (.pin 0) = readAt r.net fuel [] (.pin 0) := by
  cases fire with
  | @fire i j a b rhs active rule =>
    change a = .lapp at pos
    change b = .dupNeg at neg
    subst a; subst b
    rw [FrozenCopyRead.native_patch] at rule
    cases rule
    exact FrozenCopyRead.root_at_fuel wf active fuel

abbrev beta : Action := ⟨.lam,.app,none⟩
abbrev lambdaCopy : Action := ⟨.lam,.dupNeg,none⟩

/-- Exhaust the legal native tag table using only the physical action. -/
private theorem cases_of_fire (fire : RefFire o r f u) :
    preservesRoot f.action = true ∨ f.action.positive = .dupPos ∨
    (f.action.positive = .lapp ∧ f.action.negative = .dupNeg) ∨ f.action = beta ∨ f.action = lambdaCopy := by
  cases fire with
  | @fire i j a b rhs cut rule =>
    have pos := cut.2.2.2.1
    have neg := cut.2.2.2.2.1
    cases a <;> cases b <;> first | contradiction | exact .inl rfl | exact .inr (.inl rfl) |
      exact .inr (.inr (.inl ⟨rfl,rfl⟩)) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr rfl)))

/-- Outside beta and lambda copying, every actual rule carries a successful
    ordinary read forward. Fan/fan choices can be arbitrary, since a
    successful old traversal cannot have crossed that positive fan. -/
theorem step (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f u)
    (notBeta : f.action ≠ beta) (notCopy : f.action ≠ lambdaCopy) (seen : DemandTransparentRead.ReadsRoot r.net v) :
    DemandTransparentRead.ReadsRoot u.net v := by
  rcases cases_of_fire fire with admin | fan | ⟨app,neg⟩ | bet | copied
  · exact (RetainedRootTransport.trace_roots wf (.cons fire .nil)
      (fun x m => List.mem_singleton.mp m ▸ admin)).mp seen
  · obtain ⟨k,atRoot⟩ := seen
    exact ⟨k,RetainedRootTransport.positive_fan_at_fuel wf fire fan atRoot⟩
  · obtain ⟨k,atRoot⟩ := seen
    exact ⟨k,(copy_step wf fire app neg k).trans atRoot⟩
  · exact (notBeta bet).elim
  · exact (notCopy copied).elim

theorem trace_roots (wf : r.net.WellFormed nativeSignature [pol]) (path : Trace (RefFire o) fs r z)
    (noBeta : ∀ f ∈ fs, f.action ≠ beta) (noCopy : ∀ f ∈ fs, f.action ≠ lambdaCopy)
    (seen : DemandTransparentRead.ReadsRoot r.net v) : DemandTransparentRead.ReadsRoot z.net v := by
  induction path with
  | nil => exact seen
  | cons fire _ ih =>
    exact ih (fire.wellFormed wf) (fun f h => noBeta f (.tail _ h)) (fun f h => noCopy f (.tail _ h))
      (step wf fire (noBeta _ (.head _)) (noCopy _ (.head _)) seen)

/-- Once the ordinary root is normal, arbitrary beta firings in the rest of
    the net also preserve it. Only lambda copying is excluded in this claim. -/
theorem normal_trace (wf : r.net.WellFormed nativeSignature [pol]) (path : Trace (RefFire o) fs r z)
    (noCopy : ∀ f ∈ fs, f.action ≠ lambdaCopy) (normal : v.normal = true) (seen : DemandTransparentRead.ReadsRoot r.net v) :
    DemandTransparentRead.ReadsRoot z.net v := by
  induction path with
  | nil => exact seen
  | @cons r f u tail z fire _ ih =>
    apply ih (fire.wellFormed wf) (fun a h => noCopy a (.tail _ h))
    by_cases isBeta : f.action = beta
    · obtain ⟨k,root⟩ := seen
      exact ⟨k,RetainedRootTransport.beta_normal_at_fuel wf fire (congrArg Action.positive isBeta)
        (congrArg Action.negative isBeta) normal root⟩
    · exact step wf fire isBeta (noCopy f (.head _)) seen

open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open FiniteSourceHistory (initial step_beta)

/-- The first actual substitution gives a source witness for an entire
    suffix, even when the suffix performs arbitrarily many fan/fan rewrites
    and frozen copies. No source normalization assumption is needed. -/
theorem first_beta_suffix (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (before : ∀ x ∈ fs, x.action ≠ beta) (fire : RefFire o r f u) (isBeta : f.action = beta)
    (tail : Trace (RefFire o) gs u z) (noBeta : ∀ x ∈ gs, x.action ≠ beta)
    (noCopy : ∀ x ∈ gs, x.action ≠ lambdaCopy) :
    ∃ p reduct, FiniteSourceHistory.step (initial t) p = some reduct ∧
      (∀ v, reading.denotes (retained z) v ↔ v = reduct.erase) ∧
      (Terminal (RefStep o) z → t.NormalFormOf reduct.erase ∧ projects t (retained z)) := by
  obtain ⟨p,_,reduct,_,_,turn,values,_⟩ := NativeBetaSubstitution.first_beta_readback ct pre before fire isBeta
  have start := pre.steps.snoc (show RefStep o r u from ⟨f,fire⟩)
  have finish := (pre.append (.cons fire tail)).steps
  have raw := trace_roots (reference_compiled_wellFormed ct start) tail noBeta noCopy ((values _).mpr rfl)
  have out := NativePrefixPublicRead.ordinary ct finish raw
  refine ⟨p,reduct,turn,fun _ => ⟨fun h => reading.unique h out,fun eq => eq ▸ out⟩,fun halt => ?_⟩
  have source : t.Beta reduct.erase := by simpa only [FiniteSourceHistory.initial_erase] using step_beta turn
  have norm := DemandPhase.terminal_normal ct finish halt ((DemandTransparentTerminal.terminal_iff ct finish halt).mp raw)
  have nf : t.NormalFormOf reduct.erase := ⟨.step source (.refl _),norm⟩
  exact ⟨nf,(NativePrefixPublicRead.projects_iff_normalForm ct finish raw).mpr nf⟩

end S8S10.PortOrigin.NativeCopyReadTrace
