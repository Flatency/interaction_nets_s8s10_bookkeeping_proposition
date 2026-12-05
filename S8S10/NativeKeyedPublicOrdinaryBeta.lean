import S8S10.NativeKeyedPublicExteriorEndpoint
import S8S10.NativeOrdinaryArgumentReady

namespace S8S10.PortOrigin.NativeKeyedPublicOrdinaryBeta

open Schedule (Trace Steps)
open SourceTableSemantics (Fires)
open NativeCommReachableRoot (Reads)
open NativeKeyedPublicEndpoint (Ready)

private abbrev beta : Action := ⟨.lam,.app,none⟩

/-- An actual public β has its original Ready proof whenever its old
ordinary root reads. Its public prefix can include actual copies,
erasures and fan interactions. None of those are assumed readable. -/
theorem ready (closed : source.Closed)
    (pre : Trace (Fires R source) prior (refInit A source) r)
    (edge : Fires R source r f s) (act : f.action = beta)
    (ordinary : DemandTransparentRead.readAt r.net k [] (.pin 0) = some v) :
    Ready r f := by
  constructor
  · intro _ _ t old
    obtain ⟨fuel,hit⟩ := old
    obtain ⟨_,native,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
    have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
      cases fire with
      | @fire i j p n rhs live rule =>
        obtain rfl := congrArg Action.positive act
        obtain rfl := congrArg Action.negative act
        exact live
    exact ⟨fuel,hit,NativeOrdinaryArgumentReady.of_root
      (reference_compiled_wellFormed closed native.steps) live ordinary hit⟩
  · intro h
    rw [act] at h
    cases h
  · intro h
    rw [act] at h
    cases h

/-- Public β development follows with no additional read-tree certificate.
A successful old ordinary read also supplies the initial keyed read. -/
theorem step (closed : source.Closed)
    (pre : Trace (Fires R source) prior (refInit A source) r)
    (edge : Fires R source r f s) (act : f.action = beta)
    (ordinary : DemandTransparentRead.readAt r.net k [] (.pin 0) = some v) :
    ∃ count u, Steps Term.Beta count v u ∧ Reads s (fun _ => []) u :=
  NativeKeyedPublicEndpoint.step closed pre edge (ready closed pre edge act ordinary)
    ⟨k,NativeKeyedOrdinaryRead.of_transparent ordinary⟩

end S8S10.PortOrigin.NativeKeyedPublicOrdinaryBeta
