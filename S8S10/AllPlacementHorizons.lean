import S8S10.AmbientResultCertificate
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.AllPlacementHorizons

open PublicPrefixReplay (Observers)
open SourcePrefixReplay (Lookup bounded)
open SourceWindowExtension (Covers Sound base)
open FinitePublicCoverage (auditPrefix)
open AffinePlacements (markings place)

/-- Enumerate only applications in this source term; values of the placement
    function outside the term do not affect the initialized reference state. -/
def check (q : Lookup) (v : Observers) (src horizon : Nat) (t : Term) : Bool :=
  (markings t).all fun paths => auditPrefix q v src horizon (place paths) t

theorem check_iff : check q v m h t = true ↔ ∀ A, auditPrefix q v m h A t = true := by
  constructor
  · intro yes A
    obtain ⟨paths,mem,same⟩ := AffinePlacements.covers t A
    simpa only [auditPrefix,refInit,same] using List.all_eq_true.mp yes paths mem
  · intro all
    exact List.all_eq_true.mpr fun paths _ => all (place paths)

/-- The placement and the schedule can both be chosen after the witness
    budget. It may still depend on the term and the native horizon. -/
theorem covers_iff (sound : Sound q) (ct : t.Closed) :
    (∀ A, Covers q v A t) ↔ ∀ h, ∃ m, check q v m h t = true := by
  constructor
  · intro covers h
    have mono : NativeUniformBudget.Monotone (bounded (base q v)) :=
      fun le hit => SourcePrefixReplay.enlarge_hit hit le
    obtain ⟨m,all⟩ := NativeUniformBudget.finite_budget (markings t)
      (fun paths b => auditPrefix q v b h (place paths) t = true)
      (fun _ _ _ le yes => NativeUniformBudget.checkPrefix_mono (q := bounded (base q v)) mono le yes)
      (fun paths _ => (FinitePublicCoverage.covers_iff_horizons sound ct).mp (covers (place paths)) h)
    exact ⟨m,List.all_eq_true.mpr all⟩
  · intro common A
    apply (FinitePublicCoverage.covers_iff_horizons sound ct).mpr
    intro h
    obtain ⟨m,yes⟩ := common h
    exact ⟨m,check_iff.mp yes A⟩

end S8S10.PortOrigin.AllPlacementHorizons
