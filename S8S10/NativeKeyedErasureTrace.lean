import S8S10.NativeKeyedErasure
import S8S10.NativeKeyedShapeTrace

namespace S8S10.PortOrigin.NativeKeyedErasureTrace

open NativeBalancedFanRead (rawRead)
open NativeKeyedBetaNfrcTrace (Key)
open Schedule (Trace Steps)

/-- Add all literal erasures to the shape-preserving and beta trace class.
The erasure arm carries no root-component or admissibility proxy. -/
def SupportedFire (o : Oracle) (ctx : FanContext.Context Key) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  NativeKeyedShapeTrace.SupportedFire o ctx r f s ∨
    (RefFire o r f s ∧ (f.action.positive = .eraPos ∨ f.action.negative = .eraNeg))

private theorem actual (edge : NativeKeyedShapeTrace.SupportedFire o ctx r f s) : RefFire o r f s :=
  edge.elim (fun first => first.elim (·.1) (·.1)) (·.1)

/-- An erasure contributes zero logical beta steps, including inside a
connected component whose successful read ignores the erased region. -/
theorem trace (closed : source.Closed)
    (pre : Trace (RefFire o) prefixFrames (refInit A source) r)
    (run : Trace (SupportedFire o ctx) fs r s)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    ∃ count u outFuel, Steps Term.Beta count t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  induction run generalizing prefixFrames fuel t with
  | nil => exact ⟨0,t,fuel,.nil,old⟩
  | cons first _ ih =>
    rcases first with supported | ⟨fire,era⟩
    · obtain ⟨n,_,_,earlier,mid⟩ := NativeKeyedShapeTrace.trace closed pre (.cons supported .nil) old
      obtain ⟨m,w,l,later,last⟩ := ih (pre.append (.cons (actual supported) .nil)) mid
      exact ⟨n+m,w,l,NativeKeyedBetaFrontier.steps_append earlier later,last⟩
    · have mid := NativeKeyedErasure.fire_forward (reference_compiled_wellFormed closed pre.steps) fire era old
      exact ih (pre.append (.cons fire .nil)) mid

theorem compiled_conversion (closed : t.Closed)
    (run : Trace (SupportedFire o (fun _ => [])) fs (refInit A t) s)
    (ordinary : ReadsRoot s.net v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,src⟩ := NativeKeyedAdminEndpoint.initial A closed
  obtain ⟨_,_,_,path,last⟩ := trace closed .nil run src
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path last ordinary)

end S8S10.PortOrigin.NativeKeyedErasureTrace
