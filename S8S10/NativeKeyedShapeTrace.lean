import S8S10.NativeKeyedShapeControls
import S8S10.NativeKeyedIdentityTrace

namespace S8S10.PortOrigin.NativeKeyedShapeTrace

open NativeBalancedFanRead (rawRead)
open NativeKeyedBetaNfrcTrace (Key)
open Schedule (Trace Steps)

/-- Any shape-preserving control is admitted without a semantic side
condition. Non-direct beta retains the existing old-body support requirement. -/
def SupportedFire (o : Oracle) (ctx : FanContext.Context Key) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  NativeKeyedIdentityTrace.SupportedFire o ctx r f s ∨
    (RefFire o r f s ∧ AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true)

/-- Every shape-preserving control contributes zero source β steps.
Real prefix history, not a guessed producer assignment, accompanies the
simulation at each stage. -/
theorem trace (closed : source.Closed)
    (pre : Trace (RefFire o) prefixFrames (refInit A source) r)
    (run : Trace (SupportedFire o ctx) fs r s)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    ∃ count u outFuel, Steps Term.Beta count t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  induction run generalizing prefixFrames fuel t with
  | nil => exact ⟨0,t,fuel,.nil,old⟩
  | cons first _ ih =>
    rcases first with supported | ⟨fire,shape⟩
    · let one := Trace.cons supported .nil
      obtain ⟨n,_,_,earlier,mid⟩ :=
        NativeKeyedIdentityTrace.trace (reference_compiled_wellFormed closed pre.steps) one old
      obtain ⟨m,w,l,later,last⟩ := ih (pre.append (NativeKeyedIdentityTrace.forget one)) mid
      exact ⟨n+m,w,l,NativeKeyedBetaFrontier.steps_append earlier later,last⟩
    · obtain ⟨_,mid⟩ := (NativeKeyedShapeControls.root_equiv closed pre.steps fire shape).mp ⟨fuel,old⟩
      exact ih (pre.append (.cons fire .nil)) mid

theorem compiled_conversion (closed : t.Closed)
    (run : Trace (SupportedFire o (fun _ => [])) fs (refInit A t) s)
    (ordinary : ReadsRoot s.net v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,src⟩ := NativeKeyedAdminEndpoint.initial A closed
  obtain ⟨_,_,_,path,last⟩ := trace closed .nil run src
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path last ordinary)

end S8S10.PortOrigin.NativeKeyedShapeTrace
