import S8S10.OpenResidualSource
import S8S10.BinderNeighborSpec
import S8S10.ReferenceCertificateExamples

namespace S8S10.PortOrigin.OpenCopyLocalResult

open OpenResidualSource (reader driver)
open LastSplitDecision (policy)
open FrontCopyFanHistory (compareRequests)
open OpenTerminalChoice (intended)
open Schedule (Trace)

private theorem closed : Source.openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

private theorem full : Trace (SourceTableSemantics.Fires reader Source.openSource)
    driver.past.reverse Trace.openStart driver :=
  (SourceTableNativeCoverage.native_iff OpenResidualSource.reader_compatible closed OpenResidualSource.coverage).mpr
    (LocalTerminalDriver.frames (A := Source.openPlace) (t := Source.openSource) OpenResidualSource.finished)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem decisions : SourcePrefixReplay.accepts (fun r p n => some (LocalFanPatch.oracle policy r p n))
    [] driver.past.reverse = true := by decide +kernel

/-- The local records give exactly the source-supported choice at *every*
    reachable waiting pair of this input, including after either residual. -/
theorem local_exact : SourceDecisionView.Exact reader (fun A t => A = Source.openPlace ∧ t = Source.openSource)
    (LocalFanPatch.view policy) (LocalFanPatch.decision policy) :=
  LocalFanPatch.exact_of_halt policy OpenResidualSource.reader_compatible closed full
    ((ReferenceCertificate.stopped_iff compareRequests driver).mpr (ReferenceDriver.sound OpenResidualSource.finished).2)
    decisions

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified_root : BinderNeighborSpec.verify driver ReferenceCertificateExamples.openMoves 12 12 =
    some intended := by decide +kernel

/-- Every maximal physical schedule gives the correct binder below the inner
    lambda. All native interactions are charged, including erasures. -/
theorem maximal (run : Schedule.MaximalRun (RunStep (LocalFanPatch.implementation policy))
    (start _ Source.openPlace Source.openSource closed) out) :
    ∃ h, out = some (34,h) ∧ BinderNeighborRead.observes h.val intended ∧
      (∀ v, BinderNeighborRead.observes h.val v ↔ Source.openSource.NormalFormOf v) ∧
      ∀ {cs}, Trace (LiveFire (LocalFanPatch.implementation policy)) cs (start _ Source.openPlace Source.openSource closed) h →
        Cost.work 0 cs = 34 := by
  obtain ⟨h,result,nf,roots,work⟩ := BinderNeighborSpec.maximal_of_verify closed OpenResidualSource.finished
    decisions verified_root run
  exact ⟨h,OpenResidualSource.driver_observations.1 ▸ result,(roots _).mpr nf,roots,
    fun tr => (work tr).trans OpenResidualSource.driver_observations.1⟩

end S8S10.PortOrigin.OpenCopyLocalResult
