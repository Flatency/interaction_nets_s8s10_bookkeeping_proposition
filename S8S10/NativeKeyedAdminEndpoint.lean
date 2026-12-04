import S8S10.NativeKeyedOrdinaryRead
import S8S10.NativeKeyedAdminTrace

namespace S8S10.PortOrigin.NativeKeyedAdminEndpoint

open NativeBalancedFanRead (rawRead)
open NativeKeyedBetaNfrcTrace (Key)
open Schedule (Trace Steps)

/-- Actual initial keyed observation for arbitrary closed source syntax and
any APP/LAPP placement, including the installed root demand. -/
theorem initial (A : Placement) (closed : t.Closed) :
    ∃ fuel, rawRead (refInit A t).net (NativeRetainedFanNames.labelKey (refInit A t))
      fuel [] ctx (.pin 0) = some t :=
  ⟨_,NativeKeyedOrdinaryRead.of_transparent (DemandTransparentRead.compile_at_bound A closed)⟩

/-- Forget the keyed trace's existential output by comparing it with the
actual ordinary endpoint, without requiring any ordinary intermediate read.
This endpoint projection depends only on a source development and a keyed
read at the same physical root. It does not require terminality. -/
theorem endpoint
    (path : Steps Term.Beta count t u)
    (keyed : rawRead s.net (NativeRetainedFanNames.labelKey s) fuel []
      (fun _ => []) (.pin 0) = some u)
    (ordinary : ReadsRoot s.net v) : Steps Term.Beta count t v := by
  obtain ⟨_,read⟩ := ordinary
  have same := NativeKeyedOrdinaryRead.agrees (NativeRetainedFanNames.labelKey s) read keyed
  exact same ▸ path

/-- The compiled-keyed-to-ordinary pipeline discharges the endpoint of
obligation ② for the existing explicit administrative/non-direct-β support
class. No ordinary intermediate observation is supplied. -/
theorem compiled_endpoint (closed : t.Closed)
    (run : Trace (NativeKeyedAdminTrace.SupportedFire o (fun _ => [])) fs (refInit A t) s)
    (ordinary : ReadsRoot s.net v) : ∃ count, Steps Term.Beta count t v := by
  obtain ⟨_,src⟩ := initial A closed
  obtain ⟨count,_,_,path,last⟩ := NativeKeyedAdminTrace.trace
    (compileRoot_wellFormed A t closed) run src
  exact ⟨count,endpoint path last ordinary⟩

theorem quotient (path : Steps Term.Beta count t v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  induction path with
  | nil => rfl
  | cons first _ ih => exact (Quot.sound first).trans ih

theorem compiled_conversion (closed : t.Closed)
    (run : Trace (NativeKeyedAdminTrace.SupportedFire o (fun _ => [])) fs (refInit A t) s)
    (ordinary : ReadsRoot s.net v) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,path⟩ := compiled_endpoint closed run ordinary
  exact quotient path

end S8S10.PortOrigin.NativeKeyedAdminEndpoint
