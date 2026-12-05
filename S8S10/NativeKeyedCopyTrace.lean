import S8S10.NativeKeyedErasureTrace
import S8S10.NativeKeyedLappCopy

namespace S8S10.PortOrigin.NativeKeyedCopyTrace

open NativeBalancedFanRead (rawRead)
open NativeKeyedBetaNfrcTrace (Key)
open Schedule (Trace Steps)

/-- Frozen application copying is recognized by its actual tag pair alone,
in addition to the existing erasure/shape/beta classes. -/
def SupportedFire (o : Oracle) (ctx : FanContext.Context Key) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  NativeKeyedErasureTrace.SupportedFire o ctx r f s ∨
    (RefFire o r f s ∧ f.action.positive = .lapp ∧ f.action.negative = .dupNeg)

private theorem actual (edge : NativeKeyedErasureTrace.SupportedFire o ctx r f s) : RefFire o r f s := by
  rcases edge with (((a|a)|a)|a) <;> exact a.1

/-- Frozen application copying contributes zero logical β and reads at the
same fuel on every actual closed compile prefix. All old support predicates
are inherited without restriction on the control or copy steps. -/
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
    · obtain ⟨n,_,_,earlier,mid⟩ := NativeKeyedErasureTrace.trace closed pre (.cons supported .nil) old
      obtain ⟨m,w,l,later,last⟩ := ih (pre.append (.cons (actual supported) .nil)) mid
      exact ⟨n+m,w,l,NativeKeyedBetaFrontier.steps_append earlier later,last⟩
    · have same := NativeKeyedLappCopy.compiled_root_at_fuel closed pre.steps fire pair fuel [] ctx
      exact ih (pre.append (.cons fire .nil)) (same.trans old)

theorem compiled_conversion (closed : t.Closed)
    (run : Trace (SupportedFire o (fun _ => [])) fs (refInit A t) s)
    (ordinary : ReadsRoot s.net v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,src⟩ := NativeKeyedAdminEndpoint.initial A closed
  obtain ⟨_,_,_,path,last⟩ := trace closed .nil run src
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path last ordinary)

end S8S10.PortOrigin.NativeKeyedCopyTrace
