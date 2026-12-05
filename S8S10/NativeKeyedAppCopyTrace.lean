import S8S10.NativeKeyedCopyTrace
import S8S10.NativeKeyedAppCopy

namespace S8S10.PortOrigin.NativeKeyedAppCopyTrace

open NativeBalancedFanRead (rawRead)
open NativeKeyedBetaNfrcTrace (Key)
open Schedule (Trace Steps)

/-- Also admit APP continuation copying using only its actual tag pair.
All previously established read and beta classes are unchanged. -/
def SupportedFire (o : Oracle) (ctx : FanContext.Context Key) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  NativeKeyedCopyTrace.SupportedFire o ctx r f s ∨
    (RefFire o r f s ∧ f.action.positive = .dupPos ∧ f.action.negative = .app)

private theorem actual (edge : NativeKeyedCopyTrace.SupportedFire o ctx r f s) : RefFire o r f s := by
  rcases edge with ((((a|a)|a)|a)|a) <;> exact a.1

/-- Frozen application and APP continuation copying both contribute no
source β. The latter uses finite read-set equivalence, so it may change
the chosen fuel. This is still a concrete RefFire prefix theorem. -/
theorem trace (closed : source.Closed)
    (pre : Trace (RefFire o) prefixFrames (refInit A source) r)
    (run : Trace (SupportedFire o ctx) fs r s)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    ∃ count u outFuel, Steps Term.Beta count t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  induction run generalizing prefixFrames fuel t with
  | nil => exact ⟨0,t,fuel,.nil,old⟩
  | cons first _ ih =>
    rcases first with supported | ⟨fire,pair⟩
    · obtain ⟨n,_,_,earlier,mid⟩ := NativeKeyedCopyTrace.trace closed pre (.cons supported .nil) old
      obtain ⟨m,w,l,later,last⟩ := ih (pre.append (.cons (actual supported) .nil)) mid
      exact ⟨n+m,w,l,NativeKeyedBetaFrontier.steps_append earlier later,last⟩
    · obtain ⟨_,mid⟩ := (NativeKeyedAppCopy.compiled_root_equiv closed pre.steps fire pair).mp ⟨fuel,old⟩
      exact ih (pre.append (.cons fire .nil)) mid

theorem compiled_conversion (closed : t.Closed)
    (run : Trace (SupportedFire o (fun _ => [])) fs (refInit A t) s)
    (ordinary : ReadsRoot s.net v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,src⟩ := NativeKeyedAdminEndpoint.initial A closed
  obtain ⟨_,_,_,path,last⟩ := trace closed .nil run src
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path last ordinary)

end S8S10.PortOrigin.NativeKeyedAppCopyTrace
