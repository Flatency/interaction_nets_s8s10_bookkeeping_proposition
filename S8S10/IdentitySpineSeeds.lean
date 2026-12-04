import S8S10.IdentityOperandTransport
import S8S10.NormalInputReadback
import S8S10.FrozenDiscardResult

namespace S8S10.IdentitySpineSeeds

open IdentityOperandTransport (FanFreeResult)
open PortOrigin.ErasingIdentityPrefix (source)
open PortOrigin.FrozenDiscardIdentity (cost)

/-- Every closed normal input has a fan-free terminating witness at any
    placement, including inputs with binders of arbitrary multiplicity. -/
theorem normal (ct : t.Closed) (norm : t.normal = true) (A : Placement) :
    ∃ n ≤ 6 * (compileRoot A t).nodes.length, FanFreeResult (graphOf (compileRoot A t)) t n := by
  obtain ⟨r,done_⟩ := ConservativeCopyBound.normal_finish ct norm A (FixedReference.oracle false)
  obtain ⟨⟨n,bound,path⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,trace,count⟩ := path.labels
  have plain : ∀ f ∈ fs, f.action.pairing = none := fun f mem =>
    (show ∀ a ∈ ConservativeCopyBound.normalActions, a.pairing = none by decide)
      _ (ConservativeCopyBound.normal_actions ct norm trace f mem)
  have read := (NormalInputReadback.terminal_iff ct norm path stop).mpr rfl
  exact ⟨fs.length,count ▸ bound,FanFreeResult.of_trace (compileRoot_wellFormed A t ct) trace stop plain read⟩

/-- The discarded operand may diverge or duplicate its binder. Its physical
    disposal is included in the exact cost of the witness. -/
theorem discard (ct : t.Closed) :
    FanFreeResult (graphOf (compileRoot allLAPP (source t))) ReferenceExamples.idTerm (cost t) := by
  obtain ⟨fs,u,_,stopped,read,plain,_,path⟩ := PortOrigin.FrozenDiscardIdentity.strict_result
    (fun _ _ _ _ _ _ => False) ct
  have stop := (ReferenceCertificate.stopped_iff PortOrigin.FrontCopyFanHistory.compareRequests u).mp stopped
  rw [← PortOrigin.FrozenDiscardIdentity.reference_cost ct path stop]
  exact FanFreeResult.of_trace (compileRoot_wellFormed _ _ (PortOrigin.ErasingIdentityPrefix.closed ct))
    path stop plain read

end S8S10.IdentitySpineSeeds
