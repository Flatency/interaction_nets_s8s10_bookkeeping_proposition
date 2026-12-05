import S8S10.NativeKeyedScopedBeta
import S8S10.NativeKeyedRootCertificate

namespace S8S10.PortOrigin.NativeKeyedScopedPublicBeta

open NativeKeyedRootCertificate (Cert emptyContext)
open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)

/-- One real non-direct public beta extends a root certificate if each
old selected occurrence provides its scoped semantic witness. In
particular the ordinary reader need not resolve the old graph. -/
theorem certificate (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (edge : Fires R source r f s) (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (old : Cert source r)
    (seen : rawRead r.net (labelKey r) fuel [] emptyContext (.pin 0) = some u)
    (front : NativeKeyedBetaFrontier.FrontierBy r.net (labelKey r) f.positiveId f.negativeId
        (NativeKeyedScopedBeta.AtApp r f.positiveId f.negativeId) fuel [] emptyContext (.pin 0)) :
    Cert source s := by
  obtain ⟨_,native,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  apply NativeKeyedRootCertificate.extend old
  rintro t ⟨_,rd⟩
  have same := NativeKeyedOrdinaryRead.decode_unique seen rd
  subst t
  obtain ⟨u,k,steps,read⟩ := NativeKeyedScopedBeta.root_from_frontier
    (reference_compiled_wellFormed closed native.steps) fire beta nonidentity seen front
  exact ⟨_,u,steps,⟨k,read⟩⟩

end S8S10.PortOrigin.NativeKeyedScopedPublicBeta
