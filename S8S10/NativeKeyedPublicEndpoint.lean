import S8S10.NativeFanPublicTrace
import S8S10.NativeLamDynamicRead
import S8S10.NativeKeyedAppCopyTrace

namespace S8S10.PortOrigin.NativeKeyedPublicEndpoint

open Schedule (Trace Steps)
open SourceTableSemantics (Reader Fires)
open NativeBalancedFanRead (rawRead)
open NativeCommReachableRoot (Reads)
open NativeLamCopyPorts (lambdaCopy)

private abbrev β : Action := ⟨.lam,.app,none⟩

/-- The remaining proof obligations at an actual public frame. No
condition is required for erasure, control, or either application copy.
The three fields use only old context, wiring or production history. -/
structure Ready (r : RefState) (f : Frame) : Prop where
  nonDirect : f.action = β →
    ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) →
    ∀ term, Reads r (fun _ => []) term →
      ∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] (fun _ => []) (.pin 0) = some term ∧
        NativeKeyedUseFrontier.Residual r.net (NativeRetainedFanNames.labelKey r)
          f.positiveId f.negativeId fuel [] (fun _ => []) (.pin 0)
  lambda : f.action = lambdaCopy →
    ∀ term, Reads r (fun _ => []) term →
      ∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] (fun _ => []) (.pin 0) = some term ∧
        NativeLamDynamicCheck.Check r f fuel [] (.pin 0,fun _ => [])
  fan : f.action.positive = .dupPos → f.action.negative = .dupNeg → NativeFanPublicTrace.Gate r f

/-- Conditions are indexed by the actual public trace, not by another
trace with the same list of actions. -/
inductive Checks : {fs : List Frame} → {r s : RefState} → Trace (Fires R source) fs r s → Prop where
  | nil : Checks (.nil (s := r))
  | cons {edge : Fires R source r f u} {tail : Trace (Fires R source) fs u s}
      (ready : Ready r f) (rest : Checks tail) : Checks (.cons edge tail)

/-- Readiness evidence composes on the same public trace concatenation. -/
theorem Checks.append {left : Trace (Fires R source) fs r u}
    {right : Trace (Fires R source) gs u z}
    (a : Checks left) (b : Checks right) : Checks (left.append right) := by
  induction a with
  | nil => exact b
  | cons ready _ ih => exact .cons (edge := by assumption) ready (ih b)

private def CoveredPair (a b : Tag) : Prop :=
  AffineAdminPatch.shapePreserving a b = true ∨ (a = .eraPos ∨ b = .eraNeg) ∨
  (a = .lapp ∧ b = .dupNeg) ∨ (a = .dupPos ∧ b = .app) ∨
  (a = .lam ∧ b = .app) ∨ (a = .lam ∧ b = .dupNeg) ∨ (a = .dupPos ∧ b = .dupNeg)

private theorem classes (pos : a.principal = .pos) (neg : b.principal = .neg) : CoveredPair a b := by
  cases a <;> cases b <;>
    simp_all [CoveredPair,Tag.principal,AffineAdminPatch.shapePreserving,AffineAdminPatch.administrative]

private theorem native_classes (edge : RefFire o r f s) :
    CoveredPair f.action.positive f.action.negative := by
  cases edge with
  | @fire i j a b rhs pair rule =>
    exact classes pair.2.2.2.1 pair.2.2.2.2.1

private theorem choose_action (edge : RefFire o r f s) (p : f.action.positive = a)
    (n : f.action.negative = b) (notDups : a ≠ .dupPos ∨ b ≠ .dupNeg) :
    f.action = actionOf a b false := by
  cases edge with
  | @fire i j a' b' rhs live rule =>
    obtain rfl := p
    obtain rfl := n
    have eq := o r i j
    cases a' <;> cases b' <;> simp_all [frameOf,actionOf]

private theorem baseStep (closed : source.Closed)
    (pre : Trace (RefFire o) preFrames (refInit A source) r)
    (old : Reads r (fun _ => []) t)
    (support : NativeKeyedAppCopyTrace.SupportedFire o (fun _ => []) r f s) :
    ∃ count u, Steps Term.Beta count t u ∧ Reads s (fun _ => []) u := by
  obtain ⟨_,read⟩ := old
  obtain ⟨n,u,k,walk,last⟩ := NativeKeyedAppCopyTrace.trace closed pre (.cons support .nil) read
  exact ⟨n,u,walk,⟨k,last⟩⟩

/-- Exhaust the literal rule table on the same actual public state. The
two copying categories preserve a finite observation; a physical beta
may develop zero, one or several logical source occurrences. -/
theorem step (closed : source.Closed)
    (pre : Trace (Fires R source) preFrames (refInit A source) r)
    (edge : Fires R source r f s) (ready : Ready r f)
    (old : Reads r (fun _ => []) t) :
    ∃ count u, Steps Term.Beta count t u ∧ Reads s (fun _ => []) u := by
  obtain ⟨o,native,hit⟩ := NativeFanPublicTrace.replay_edge pre edge
  rcases native_classes hit with shape|era|lapp|appCopy|beta|lamCopy|dd
  · exact baseStep closed native old (.inl (.inl (.inl (.inr ⟨hit,shape⟩))))
  · exact baseStep closed native old (.inl (.inl (.inr ⟨hit,era⟩)))
  · exact baseStep closed native old (.inl (.inr ⟨hit,lapp⟩))
  · exact baseStep closed native old (.inr ⟨hit,appCopy⟩)
  · have act : f.action = β := choose_action hit beta.1 beta.2 (.inl (by decide))
    by_cases direct : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2)
    · exact baseStep closed native old (.inl (.inl (.inl (.inl (.inr ⟨hit,act,direct⟩)))))
    · obtain ⟨_,read,support⟩ := ready.nonDirect act direct t old
      obtain ⟨u,k,path,last⟩ := NativeKeyedUseFrontier.root_develop
        (reference_compiled_wellFormed closed native.steps) hit act direct read support
      exact ⟨_,u,path,⟨k,last⟩⟩
  · have act : f.action = lambdaCopy := choose_action hit lamCopy.1 lamCopy.2 (.inl (by decide))
    obtain ⟨_,read,check⟩ := ready.lambda act t old
    exact ⟨0,t,.nil,NativeLamDynamicRead.boundary_forward closed native.steps hit act read check⟩
  · exact ⟨0,t,.nil,(NativeFanPublicTrace.root_equiv_step closed pre ⟨edge,ready.fan dd.1 dd.2⟩ _).mp old⟩

/-- A counted source β development along a concrete public trace with
only the three remaining readiness classes. -/
theorem trace (closed : source.Closed)
    (pre : Trace (Fires R source) preFrames (refInit A source) r)
    (run : Trace (Fires R source) fs r s) (check : Checks run)
    (old : Reads r (fun _ => []) t) :
    ∃ count u, Steps Term.Beta count t u ∧ Reads s (fun _ => []) u := by
  induction check generalizing preFrames t with
  | nil => exact ⟨0,t,.nil,old⟩
  | cons ready _ ih =>
    obtain ⟨n,v,earlier,mid⟩ := step closed pre (by assumption) ready old
    obtain ⟨k,w,later,last⟩ := ih (pre.append (.cons (by assumption) .nil)) mid
    exact ⟨n+k,w,NativeKeyedBetaFrontier.steps_append earlier later,last⟩

/-- This is the original ordinary endpoint conversion, without any
intermediate ordinary readability requirement. What is still missing
for the universal contract is deriving Checks on every admitted trace. -/
theorem compiled_conversion (closed : source.Closed)
    (run : Trace (Fires R source) fs (refInit A source) s) (check : Checks run)
    (ordinary : ReadsRoot s.net v) : Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  obtain ⟨_,_,path,⟨_,read⟩⟩ := trace closed .nil run check (NativeKeyedAdminEndpoint.initial A closed)
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path read ordinary)

end S8S10.PortOrigin.NativeKeyedPublicEndpoint
