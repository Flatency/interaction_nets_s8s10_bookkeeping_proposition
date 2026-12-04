import S8S10.NativeBetaReadableDevelopment
import S8S10.NativeResidualBetaIdentity

/-! The actual non-direct and direct-identity theorems exhaust APP beta.
The transfer law assumes only an old root read; the output and logical
contraction count are constructed, never provided as a certificate. -/
namespace S8S10.PortOrigin.NativeReadableBetaAdapter

/-- Strong ordinary-read adapter, independent of the pairing oracle.
Physical beta length is not equated with the logical count. -/
def Law : Prop := ∀ {o : Oracle} {r : RefState} {f : Frame} {s : RefState} {t : Term},
  r.net.WellFormed nativeSignature [.neg] → RefFire o r f s →
  f.action = ⟨.lam,.app,none⟩ → DemandTransparentRead.ReadsRoot r.net t →
  ∃ count w, Schedule.Steps Term.Beta count t w ∧ DemandTransparentRead.ReadsRoot s.net w

/-- Actual #14 non-direct theorem, complemented by the existing identity
proof. No support predicate or anticipated endpoint read is introduced. -/
theorem complete : Law := by
  intro o r f s t wf step beta old
  by_cases direct : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2)
  · obtain ⟨fuel,seen⟩ := old
    obtain ⟨w,count,_,path,post⟩ := NativeResidualBeta.identity_at wf step beta direct
      (e := .pin 0) (by trivial) seen
    exact ⟨count,w,path,fuel,post⟩
  · exact NativeBetaReadableDevelopment.fire wf step beta direct old

end S8S10.PortOrigin.NativeReadableBetaAdapter
