import S8S10.AllPlacementHorizons

namespace S8S10.PortOrigin.CertifiedCostBound

open PublicPrefixReplay (Observers)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open Schedule (Steps Terminal)
open SourceWindowExtension (Sound Covers reference)
open AmbientResultCertificate (Certified)

/-- The size and work arguments need only satisfy the proposed bound on
    pairs actually attained together by a terminating compiled input. -/
def OnTerminals (F : Cost.Bound) : Prop :=
  ∀ {A t k r}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
    Terminal (RefStep compareRequests) r → k ≤ F (compileRoot A t).nodes.length k

theorem cost_iff (sound : Sound q) (cover : ∀ {t}, t.Closed → ∀ A, Covers q v A t) (rem : Paired) :
    CostBound (reference q v rem) implementation F ↔ OnTerminals F := by
  constructor
  · intro bound A t k r ct path halt
    let sim := FrontCopyFanRefinement.refinement
    obtain ⟨g,actual,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial A t ct) path
    have stopped := sim.coupled_halt FrontCopyMachine.commit_visible rel halt
    obtain ⟨cs,trace,_⟩ := actual.labels
    have publicPath := (FinitePublicCoverage.steps_iff sound ct (cover ct A) rem).mp path
    have publicStop := (ref_terminal_iff (reference q v rem) r).mpr ((ref_terminal_iff _ r).mp halt)
    have paid := bound A t ct k r cs g publicPath publicStop trace stopped
    rwa [FrontCopyFanRefinement.work_eq_reference ct path halt trace stopped] at paid
  · intro bound A t ct k r cs g path halt actual stopped
    have native := (FinitePublicCoverage.steps_iff sound ct (cover ct A) rem).mpr path
    have ends := (ref_terminal_iff compareRequests r).mpr ((ref_terminal_iff _ r).mp halt)
    rw [FrontCopyFanRefinement.work_eq_reference ct native ends actual stopped]
    exact bound ct native ends

/-- The horizon premise covers diverging inputs as well. All placements of
    one source use the same finite budget for a given horizon. The cost
    condition is independent of the two UTLC obligations. -/
theorem meets_iff (sound : Sound q) (v : Observers) (rem : Paired) (F : Cost.Bound)
    (horizons : ∀ {t}, t.Closed → ∀ h, ∃ m, AllPlacementHorizons.check q v m h t = true) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm)
      (FanBindingSearch.extend (ForkChildReference.extend (ForkOperandReplay.extend (SourceWindowExtension.extend q rem))))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (reference q v rem)
      implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical F AmbientCopySpec.reference ↔
      OnTerminals F ∧
      (∀ {t A n r}, t.Closed → ReferenceDriver.finish? compareRequests n (refInit A t) = some r →
        ∃ w, Certified q v n A t w) ∧
      (∀ {t w}, t.Closed → t.NormalFormOf w → ∃ n, Certified q v n allLAPP t w) := by
  have cover {t : Term} (ct : t.Closed) (A : Placement) : Covers q v A t :=
    (AllPlacementHorizons.covers_iff sound ct).mpr (horizons ct) A
  have certs := AmbientResultCertificate.meets_iff_certificates sound v rem
    (fun ct A => (FinitePublicCoverage.covers_iff_horizons sound ct).mp (cover ct A))
  have tight : CostBound (reference q v rem) implementation (fun _ k => k) :=
    (cost_iff sound cover rem).mpr (fun _ _ _ => Nat.le_refl _)
  constructor
  · rintro ⟨adequate,cost,sim⟩
    exact ⟨(cost_iff sound cover rem).mp cost,certs.mp ⟨adequate,tight,sim⟩⟩
  · rintro ⟨work,output⟩
    obtain ⟨adequate,_,sim⟩ := certs.mpr output
    exact ⟨adequate,(cost_iff sound cover rem).mpr work,sim⟩

end S8S10.PortOrigin.CertifiedCostBound
