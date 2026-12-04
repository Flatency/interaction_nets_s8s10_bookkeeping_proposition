import S8S10.CompleteKeySpecification
import S8S10.NeededResultSpec

namespace S8S10.PortOrigin.CompleteKeyLampingStandard

open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open ReachableSourceReference (Determined closedInputs ExpansionClosed)
open LampingProjection (encode)
open Lamping.Lambda (HasNF)

/-- Only the upstream observer uses needed scheduling. No steps of the
    S8S10 scheduler are prescribed in this terminal test. -/
def EndsAtNeeded (D : Reports) (obs : ReferenceObservation) : Prop :=
  ∀ {A t fs z} (ct : t.Closed), Halt D A t fs z →
    ∃ (h : HasNF (encode t)) (v : Term), obs.denotes z v ∧ NeededResultSpec.result ct h = encode v

private theorem stopped (r : RefState) : ReferenceCertificate.stopped r.net = true ↔ NoActivePair nativeSignature r.net :=
  (ReferenceCertificate.stopped_iff (fun _ _ _ => false) r).trans (ref_terminal_iff _ _)

/-- Equivalent reference requirements with the actual output of Flatency's
    needed graph evaluator. The last obligation is backwards closure of native
    halting under one source nextBeta, only at the conservative placement. -/
theorem contract_iff (D : Reports) (obs : ReferenceObservation) :
    Contract D obs ↔ Determined (reader D) closedInputs ∧ EndsAtNeeded D obs ∧ ExpansionClosed (reader D) := by
  rw [← CompleteKeySpecification.specification,ReachableSourceReference.exists_adequate_for_iff]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · intro ends A t fs z ct halt
    obtain ⟨v,read,res⟩ := ends ct halt.1 ((stopped _).mpr halt.2)
    obtain ⟨h,eq⟩ := (NeededResultSpec.graph_result_iff ct).mp res
    exact ⟨h,v,read,eq⟩
  · intro ends A t fs z ct tr stop
    obtain ⟨h,v,read,eq⟩ := ends ct ⟨tr,(stopped _).mp stop⟩
    exact ⟨v,read,(NeededResultSpec.graph_result_iff ct).mpr ⟨h,eq⟩⟩

/-- In particular, every variable may be checked against an actual graph
    access path at the same needed endpoint, including rejection of wrong
    binders. Source normalizability follows from the observed native halt. -/
theorem halt_binders (spec : Contract D obs) (ct : t.Closed) (halt : Halt D A t fs z) :
    ∃ (h : HasNF (encode t)) (v : Term), obs.denotes z v ∧ NeededResultSpec.result ct h = encode v ∧
      ∀ p b, LampingProjection.AccessBinds (LampingNeededCertificate.target ct h).net (.inl ()) p b ↔
        Source.binderAt v p = some b := by
  obtain ⟨h,v,read,eq⟩ := ((contract_iff D obs).mp spec).2.1 ct halt
  have nf := (LampingProjection.lampingResult_iff ct).mp ((NeededResultSpec.graph_result_iff ct).mpr ⟨h,eq⟩)
  exact ⟨h,v,read,eq,fun _ _ => LampingProjection.accessBinds_iff _ _ (LampingNeededCertificate.matches_nf ct h nf)⟩

end S8S10.PortOrigin.CompleteKeyLampingStandard
