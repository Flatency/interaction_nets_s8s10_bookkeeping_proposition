import S8S10.RepresentativePortReplay

namespace S8S10.PortOrigin.SingletonFamilyScript

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (step initial)
open LampingProjection (encode address direction familyAt)
open RepresentativePortReplay (FamilyScript)

/-- For a script of singleton rounds, test each current redex family in
    the initial labelling, then perform its actual marked source beta.
    A family with two current members cannot pass a singleton round. -/
def verify (t : S8S10.Term) (s : Marked) (prior : List Lambda.Path) : List Addr → Bool
  | [] => true
  | cut :: tail =>
    let p := cut.map direction
    familyAt (encode t) prior p == some [p] &&
      (step s cut).any (fun u => verify t u (prior ++ [p]) tail)

private theorem back (p : Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> exact congrArg (_ :: ·) ih

private theorem extend {t : S8S10.Term} (s : Marked)
    (h : Lambda.ParallelHistory (encode t) (encode s.erase)) (whole : Lambda.CompleteDerivation h)
    (passed : verify t s h.derivation.paths todo = true) :
    FamilyScript t (h.derivation.paths.map address ++ todo) := by
  induction todo generalizing s with
  | nil => exact ⟨_,h,whole,(List.append_nil _).symm⟩
  | cons cut tail ih =>
    obtain ⟨family,ok⟩ := Bool.and_eq_true_iff.mp passed
    cases fire : step s cut with
    | none => simp [fire] at ok
    | some u =>
      let b := LampingProjection.beta_at fire
      let turn := Lambda.singleContraction b
      let next := h.append (.single turn)
      have member := LampingProjection.whole_of_familyAt h ⟨_,b.redex⟩ (beq_iff_eq.mp family) turn
      have full : Lambda.CompleteDerivation next := .step whole member
      have paths : next.derivation.paths = h.derivation.paths ++ [cut.map direction] := by
        rw [Lambda.ParallelHistory.derivation_append]; rfl
      have after_ := ih u next full (by rw [paths]; simpa [fire] using ok)
      simpa [paths,List.map_append,back,List.append_assoc] using after_

theorem sound {t : S8S10.Term} (ok : verify t (initial t) [] script = true) : FamilyScript t script := by
  have start (eq : (initial t).erase = t) :
      ∃ h : Lambda.ParallelHistory (encode t) (encode (initial t).erase),
        Lambda.CompleteDerivation h ∧ h.derivation.paths = [] := by
    rw [eq]
    exact ⟨_,.nil _,rfl⟩
  obtain ⟨seed,full,paths⟩ := start (FiniteSourceHistory.initial_erase _)
  simpa [paths] using extend (initial t) seed full (todo := script) (paths.symm ▸ ok)

end S8S10.PortOrigin.SingletonFamilyScript
