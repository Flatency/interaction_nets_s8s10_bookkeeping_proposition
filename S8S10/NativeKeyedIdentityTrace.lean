import S8S10.NativeKeyedIdentity
import S8S10.NativeKeyedAdminEndpoint

namespace S8S10.PortOrigin.NativeKeyedIdentityTrace

open NativeBalancedFanRead (rawRead)
open Schedule (Trace Steps)
open NativeKeyedBetaNfrcTrace (Key)

/-- The earlier trace class, extended by every actual direct identity β.
The direct case needs only the literal binder/body wire. -/
def SupportedFire (o : Oracle) (ctx : FanContext.Context Key) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  NativeKeyedAdminTrace.SupportedFire o ctx r f s ∨
    (RefFire o r f s ∧ f.action = ⟨.lam,.app,none⟩ ∧
      r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))

theorem forget (run : Trace (SupportedFire o ctx) fs r s) : Trace (RefFire o) fs r s := by
  induction run with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (first.elim (·.1) (·.1)) ih

/-- All eight administrative controls and all direct identity betas, plus
non-direct betas whose actual old body has the previous residual support. -/
theorem trace (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (SupportedFire o ctx) fs r s)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    ∃ count u outFuel, Steps Term.Beta count t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  induction run generalizing fuel t with
  | nil => exact ⟨0,t,fuel,.nil,old⟩
  | cons first _ ih =>
    rcases first with supported | ⟨fire,beta,body⟩
    · obtain ⟨n,_,_,steps,mid⟩ := NativeKeyedAdminTrace.trace wf (.cons supported .nil) old
      obtain ⟨m,w,l,more,last⟩ := ih (supported.1.wellFormed wf) mid
      exact ⟨n+m,w,l,NativeKeyedBetaFrontier.steps_append steps more,last⟩
    · obtain ⟨_,steps,mid⟩ := NativeKeyedIdentity.fire_develop wf fire beta body (by trivial) old
      obtain ⟨m,w,l,more,last⟩ := ih (fire.wellFormed wf) mid
      exact ⟨_+m,w,l,NativeKeyedBetaFrontier.steps_append steps more,last⟩

theorem compiled_conversion (closed : t.Closed)
    (run : Trace (SupportedFire o (fun _ => [])) fs (refInit A t) s)
    (ordinary : ReadsRoot s.net v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,src⟩ := NativeKeyedAdminEndpoint.initial A closed
  obtain ⟨_,_,_,path,last⟩ := trace (compileRoot_wellFormed A t closed) run src
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path last ordinary)

end S8S10.PortOrigin.NativeKeyedIdentityTrace
