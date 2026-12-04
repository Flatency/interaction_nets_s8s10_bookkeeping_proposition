import S8S10.AmbientResultCertificate
import S8S10.NativeFanBudget

namespace S8S10.PortOrigin.ErasedOmegaCertificate

open ReferenceExamples (idTerm omega dupTerm)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps InfiniteRun Terminal)
open PublicPrefixReplay (Observers)

def source : Term := .app (.lam idTerm) omega

theorem closed : source.Closed := by simp [source,idTerm,omega,dupTerm,Term.Closed,Term.Scoped]

/-- Reducing inside the unused argument forever gives a genuine infinite
    source path; contracting the root instead gives I in one source step. -/
theorem infinite_source : InfiniteRun Term.Beta source :=
  ⟨fun _ => source,rfl,fun _ => Term.Beta.arg (Term.Beta.contract _ _)⟩

theorem no_exhaustion (m : Nat) : FiniteSourceHistory.check (fun _ => true) m (FiniteSourceHistory.initial source) = false := by
  cases hit : FiniteSourceHistory.check (fun _ => true) m (FiniteSourceHistory.initial source) with
  | false => rfl
  | true => exact ((SourceExhaustion.exists_check_iff _).mp ⟨m,hit⟩
      (by simpa only [FiniteSourceHistory.initial_erase] using infinite_source)).elim

private def finish := ReferenceDriver.finish? compareRequests 15 (refInit allLAPP source)
private def endpoint := finish.get (by decide +kernel)

/-- The driver checks all fifteen structural steps, including erasure.
    A label-diamond argument, rather than enumerating the erasure orders,
    shows that no native schedule can expose a live fan/fan pair. -/
theorem verify (v : Observers) :
    AmbientResultCertificate.certify (fun _ _ _ => none) v 0 15 0 [[]] allLAPP source = some idTerm := by
  have done_ : ReferenceDriver.finish? compareRequests 15 (refInit allLAPP source) = some endpoint :=
    (Option.some_get _).symm
  obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound done_
  have zero : NativeFanBudget.fanCount endpoint = 0 := by decide +kernel
  have old : NativeCoverageTree.Covered (PublicPrefixReplay.base v) compareRequests (refInit allLAPP source) :=
    NativeFanBudget.zero_covered closed path stop zero _
  have bound : NativeCoverageTree.Bounded compareRequests 15 (refInit allLAPP source) := fun pre =>
    (NativeDriverBound.finish_iff_bound closed allLAPP 15).mp (by simp [done_]) _ _ pre
  have audit := FinitePublicCoverage.audit_of_base (q := fun _ _ _ => none)
    (fun _ _ _ hit => by contradiction) closed (NativeCoverageTree.check_iff.mpr ⟨bound,old⟩)
  have read : AmbientResultCertificate.readAt endpoint 0 = some idTerm := by decide +kernel
  have beta : ∃ u, FiniteSourceHistory.run (FiniteSourceHistory.initial source) [[]] = some u ∧ u.erase = idTerm :=
    ⟨_,rfl,rfl⟩
  obtain ⟨u,legal,eq⟩ := beta
  have result := AmbientResultCertificate.verify_of_read closed path stop read legal eq rfl
  simp [AmbientResultCertificate.certify,audit,guard,done_,result]

end S8S10.PortOrigin.ErasedOmegaCertificate
