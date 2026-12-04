import S8S10.RepeatedCoverageFrontier
import S8S10.LazyIdentitySpine
import S8S10.DeepForkExample

namespace S8S10.PortOrigin.NamedSourceObligations

open FrontCopyFanHistory (compareRequests)

/-- Changing the fuel of a deterministic driver cannot change its successful
    terminal result. -/
private theorem finish_unique (left : ReferenceDriver.finish? o k s = some r)
    (right : ReferenceDriver.finish? o j s = some u) : r = u := by
  have zero {s r u : RefState} {j : Nat} (here : ReferenceDriver.finish? o 0 s = some r)
      (other : ReferenceDriver.finish? o j s = some u) : r = u := by
    obtain ⟨⟨n,hn,pre⟩,stop⟩ := ReferenceDriver.sound here
    obtain rfl : n = 0 := by omega
    cases pre
    obtain ⟨⟨_,_,path⟩,_⟩ := ReferenceDriver.sound other
    cases path with
    | nil => rfl
    | cons edge _ => exact (stop _ edge).elim
  induction k generalizing j s with
  | zero => exact zero left right
  | succ k ih =>
    cases j with
    | zero => exact (zero right left).symm
    | succ j =>
      simp only [ReferenceDriver.finish?] at left right
      split at left <;> rename_i eq
      · exact (Option.some.inj left).symm.trans (by simpa [eq] using right)
      · exact ih left (by simpa [eq] using right)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem deep_read :
    (ReferenceDriver.finish? compareRequests 15 DeepForkExample.initial).bind
      (fun r => Readback.readAt r.net 8 [] (.pin 0)) = some IdentitySpineDriver.identity := by
  decide +kernel

/-- Five uses of the outer binder reduce to the identity. The ordinary
    root read at the halted physical state is enough for the ambient reader. -/
theorem deep_driver_sound (done_ : ReferenceDriver.finish? compareRequests k DeepForkExample.initial = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta DeepForkExample.source = Quot.mk Term.Beta v := by
  obtain ⟨s,done₁,read⟩ := Option.bind_eq_some_iff.mp deep_read
  obtain rfl := finish_unique done₁ done_
  have ordinary : ReadsRoot s.net IdentitySpineDriver.identity := ⟨8,read⟩
  have normal : DeepForkExample.source.NormalFormOf IdentitySpineDriver.identity :=
    Term.normalizeFor_sound (fuel := 6) (by decide)
  exact ⟨_,(AmbientCopySpec.of_ordinary ordinary).mpr rfl,
    (Term.churchRosser ..).mpr ⟨_,normal.1,.refl _⟩⟩

/-- Match the compiled initial state, so placements that yield the same net
    use the same terminal conversion theorem. -/
def Known (s : RefState) : Prop :=
  s = RepeatedTrace.initial ∨ s = DeepForkExample.initial ∨ ∃ B n, s = refInit B
    (IdentitySpineDriver.spine n IdentitySpineDriver.identity)

private theorem transfer {A B : Placement} {t u : Term}
    (ct : t.Closed) (cu : u.Closed) (same : refInit A t = refInit B u)
    (sound : ∀ {k r}, ReferenceDriver.finish? compareRequests k (refInit B u) = some r →
      ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta u = Quot.mk Term.Beta v)
    (hit : ReferenceDriver.finish? compareRequests k (refInit A t) = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  have source := compileRoot_injective_source (A := A) (B := B) ct cu
    (congrArg (fun s : RefState => graphOf s.net) same)
  rw [source]
  exact sound (same ▸ hit)

theorem known_sound (ct : t.Closed) (known : Known (refInit A t))
    (hit : ReferenceDriver.finish? compareRequests k (refInit A t) = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  rcases known with repeated | deep | ⟨B,n,spine⟩
  · exact transfer (B := RepeatedTrace.placement) ct RepeatedCoverageFrontier.closed
      repeated RepeatedCoverageFrontier.driver_sound hit
  · exact transfer (B := DeepForkExample.placement) ct DeepForkExample.closed
      deep deep_driver_sound hit
  · have ci : IdentitySpineDriver.identity.Closed := Nat.zero_lt_succ _
    exact transfer (B := B) ct (IdentitySpineDriver.closed ci n) spine LazyIdentitySpine.driver_sound hit

/-- Conversion remains to be proved only for reducible inputs outside the
    discharged classes. The conservative copy bound has its own domain. -/
def Remaining : Prop :=
  (∀ {A t k r}, t.Closed → (∃ u, t.Beta u) → ¬ ResidualSourceSpec.Discharged A t →
    ¬ Known (refInit A t) → ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
  (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
    t ≠ ThreeUseLocalDomain.source → FrontCopyFanRefinement.BoundedCopies allLAPP t)

theorem remaining_iff : ResidualSourceSpec.RemainingSourceObligations ↔ Remaining := by
  constructor
  · rintro ⟨convert, bound⟩
    exact ⟨fun ct red old _ hit => convert ct red old hit, bound⟩
  · rintro ⟨convert, bound⟩
    refine ⟨?_, bound⟩
    intro A t k r ct red old hit
    by_cases named : Known (refInit A t)
    · exact known_sound ct named hit
    · exact convert ct red old named hit

theorem reference_meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : ForkChainSpec.Outside remaining) :
    MeetsSpec (ForkChainSpec.PairedAt remaining) (ResidualSourceSpec.reference provide (ForkChainSpec.extend remaining))
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ Remaining :=
  (ForkChainSpec.reference_meets_iff provide outside).trans remaining_iff

theorem meets_iff (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (completion : ForkChainSpec.Completes fallback remaining) (outside : ForkChainSpec.Outside remaining) :
    MeetsSpec (ForkChainSpec.PairedAt remaining) (ForkChainSpec.oracle provide fallback)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔ Remaining :=
  (ForkChainSpec.meets_iff provide completion outside).trans remaining_iff

end S8S10.PortOrigin.NamedSourceObligations
