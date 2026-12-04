import S8S10.IdentityPhysicalCopyBound
import S8S10.AmbientHistorySpecification

namespace S8S10.PortOrigin.IdentityHeadCriterion

open IdentitySpineDriver (identity spine)
open IdentitySpineComposition (operandPlacement)
open IdentityPhysicalCopyBound (StageBound)
open SourceTableDriverCriterion (DriverSound)
open SourceTableSemantics (Compatible)
open SourceTableReference (Coherent paired answer)
open SourceTableProblem (Coverage)
open SourceTableProofObligations (DriverCost)

/-- Stop stripping when the term is no longer a direct application of I. -/
def Core (t : Term) : Prop := ∀ u, t ≠ .app identity u

theorem factor (t : Term) : ∃ k u, t = spine k u ∧ Core u := by
  induction t with
  | var n => exact ⟨0,_,rfl,fun _ impossible => by cases impossible⟩
  | lam t => exact ⟨0,_,rfl,fun _ impossible => by cases impossible⟩
  | app fn arg _ ih =>
    by_cases head : fn = identity
    · obtain ⟨k,u,eq,core⟩ := ih
      exact ⟨k+1,u,by rw [head,eq]; rfl,core⟩
    · exact ⟨0,_,rfl,fun _ same => head (Term.app.inj same).1⟩

private theorem closed_operand (k : Nat) (h : (spine k t).Closed) : t.Closed := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.2

/-- The same public specification, source-table coverage and arbitrary cost
    function. Terminal correctness and the normalization copy bound need
    only be supplied for the operand left after all outer identities. -/
theorem criterion (s : SourceTableSearch.Search R) (ok : Compatible R) (coherent : Coherent R)
    (fallback : Oracle) (F : Cost.Bound) :
    (Coverage R ∧ MeetsSpec (paired R) (SourcePrefixReplay.completeWith (answer R) fallback)
      FrontCopyMachine.implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical F
      AmbientHistoryRead.reference) ↔
    (∀ {t}, t.Closed → ∀ A h, ∃ m, s.checkpoint A t h m = true) ∧
    (∀ {t}, t.Closed → Core t → ∀ A, DriverSound A t) ∧
    (∀ {t}, t.Closed → Core t → (∃ v, t.NormalFormOf v) → ∃ b, StageBound allLAPP t b) ∧
    DriverCost F := by
  rw [AmbientHistorySpecification.criterion s ok coherent fallback F]
  constructor
  · rintro ⟨coverage,sound,finite,cost⟩
    exact ⟨coverage,fun ct _ => sound ct,fun ct _ => finite ct,cost⟩
  · rintro ⟨coverage,sound,finite,cost⟩
    refine ⟨coverage,?_,?_,cost⟩
    · intro t ct A
      obtain ⟨k,u,rfl,core⟩ := factor t
      have cu := closed_operand k ct
      rw [IdentityPhysicalOutcomes.driver_iff k A cu]
      apply sound cu core
    · intro t ct nf
      obtain ⟨k,u,rfl,core⟩ := factor t
      have cu := closed_operand k ct
      obtain ⟨v,nfv⟩ := nf
      obtain ⟨b,bound⟩ := finite cu core ⟨v,(IdentitySpineComposition.source_nf k).mp nfv⟩
      exact ⟨b,(IdentityPhysicalCopyBound.bound_iff k allLAPP cu b).mpr ((IdentitySpineComposition.frozen k).1.symm ▸ bound)⟩

end S8S10.PortOrigin.IdentityHeadCriterion
