import S8S10.SourceTableProofObligations
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.SourceTableSearch

open Schedule (Trace)
open SourceTableSemantics (Compatible)
open SourceTableReference (Covered)
open AffinePlacements (markings place)
open TraceSourceJoin (contacts)

theorem Search.check_mono (s : Search R) (ct : t.Closed)
    (path : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit A t) u)
    (le : m ≤ k) (yes : s.check m fs = true) : s.check k fs = true := by
  rw [Search.check,TraceSourceJoin.accepts_iff_contacts] at yes ⊢
  intro c mem
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c mem
  obtain ⟨xs,rows,len,obs,pick⟩ := (s.exact_iff ct pre).mp (yes c mem)
  exact (s.exact_iff ct pre).mpr ⟨xs,rows,Nat.le_trans len le,obs,pick⟩

/-- All actual application markings of one input, with a single source
    budget shared across markings and across all contacts at a horizon. -/
def Search.allMarkings (s : Search R) (t : Term) (h m : Nat) : Bool :=
  (markings t).all fun paths => s.checkpoint (place paths) t h m

theorem Search.allMarkings_iff (s : Search R) (ok : Compatible R) (ct : t.Closed) :
    (∀ A, Covered R A t) ↔ ∀ h, ∃ m, s.allMarkings t h m = true := by
  constructor
  · intro cover h
    let passed (paths : List (List Branch)) (m : Nat) := s.checkpoint (place paths) t h m = true
    obtain ⟨m,all⟩ := NativeUniformBudget.finite_budget (markings t) passed
      (fun paths _ _ le yes => s.check_mono ct (ExecutableProducerSchedule.chain (place paths) t h).path le yes)
      (fun paths _ => (s.coverage_iff ok ct (place paths)).mp (cover _) h)
    exact ⟨m,List.all_eq_true.mpr all⟩
  · intro checks A
    obtain ⟨paths,mem,same⟩ := AffinePlacements.covers t A
    have cov : Covered R (place paths) t := (s.coverage_iff ok ct _).mpr (by
      intro h; obtain ⟨m,all⟩ := checks h
      exact ⟨m,List.all_eq_true.mp all paths mem⟩)
    intro fs r p n tr live
    exact cov (by simpa only [refInit,same] using tr) live

end S8S10.PortOrigin.SourceTableSearch
