import S8S10.NativeKeyedRootCertificate
import S8S10.NativeLamRevisitPhysical

/-! The all-APP delta-K checkpoint after three real public steps has a
keyed observation with a two-step source development. The actual forced
front-copy is a one-step extension preserving this state certificate. -/
namespace S8S10.PortOrigin.NativeKeyedRevisitCertificate

open Schedule (Trace Steps)
open SourceTableSemantics (Fires)
open NativeLamChainWitness (source s0 f0 f1 closed)
open NativeLamRequestRevisitWitness (s3 f2 value boundary_read)
open NativeLamFrontCopyWitness (s4 f3)
open NativeKeyedRootCertificate (Cert)

private def k : Term := .lam (.lam (.var 1))

theorem source_path : Steps Term.Beta 2 source value := by
  have outer : Term.Beta source (.app k k) := Term.Beta.contract (.app (.var 0) (.var 0)) k
  have inner : Term.Beta (.app k k) value := Term.Beta.contract (.lam (.var 1)) k
  exact .cons outer (.cons inner .nil)

theorem at_checkpoint : Cert source s3 :=
  ⟨2,value,source_path,⟨9,boundary_read _⟩⟩

theorem no_nonfront : ¬ NativeKeyedPublicPriorityCertificate.Nonfront s3 11 := by
  rintro ⟨tree,q,record,dec⟩
  rw [NativeLamRequestRevisitWitness.request_record] at record
  cases Option.some.inj record
  rw [NativeLamRequestRevisitWitness.request_front] at dec
  cases dec

/-- Every actual active pair is a front copy, not an uncovered control rule. -/
theorem only_front_copy (hit : ActiveAt nativeSignature s3.net i j a b) :
    a = .lam ∧ b = .dupNeg ∧ ¬ NativeKeyedPublicPriorityCertificate.Nonfront s3 j :=
  NativeLamRevisitPhysical.only_front no_nonfront hit

private theorem nonfan (edge : RefFire o r f s) (off : f.action.pairing = none) :
    Fires R source r f s :=
  SourceTableSemantics.of_justified edge (by intro b paired; rw [off] at paired; cases paired)

theorem forced_extension (R : SourceTableSemantics.Reader) :
    Trace (Fires R source) [f0,f1,f2] s0 s3 ∧
    Trace (Fires R source) [f3] s3 s4 ∧ Cert source s3 ∧ Cert source s4 :=
  ⟨.cons (nonfan NativeLamChainWitness.fire0 rfl)
      (.cons (nonfan NativeLamChainWitness.fire1 rfl)
        (.cons (nonfan NativeLamRequestRevisitWitness.fire2 rfl) .nil)),
    .cons (nonfan NativeLamFrontCopyWitness.fire3 rfl) .nil,
    at_checkpoint, ⟨2,value,source_path,⟨9,NativeLamFrontCopyWitness.boundary_read _⟩⟩⟩

end S8S10.PortOrigin.NativeKeyedRevisitCertificate
