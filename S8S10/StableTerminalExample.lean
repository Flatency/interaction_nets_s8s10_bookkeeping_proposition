import S8S10.StableTerminalObservations
import S8S10.LampingSourceRealization

namespace S8S10.PortOrigin.StableTerminalExample
open Lamping
open Source (Addr)
open StableTerminalObservations (guarded graphView rows probe initialGraph)
open LampingProjection (encode)
open FiniteSourceHistory (initial step)

private def identityCall : Term := .app (.lam (.var 0)) (.var 0)
private def context (l r : Term) : Term := .lam (.app (.app (.var 0) l) r)

def input := context identityCall identityCall
def answer := context (.var 0) (.var 0)
private def leftOnly := context (.var 0) identityCall
private def rightOnly := context identityCall (.var 0)
def leftPath : Addr := [.body,.fn,.arg]
def rightPath : Addr := [.body,.arg]

private theorem closed : input.Closed := by simp [input,context,identityCall,Term.Closed,Term.Scoped]

/-- For λz. (z (I z)) (I z), one upstream trace contracts the left I,
    another contracts the right I. Each endpoint still has a redex. Only
    their combined stable addresses cover the proposed normal form. -/
theorem separate :
    ∃ g h ls rs,
      AG.GraphTrace (initialGraph input) g ls ∧ AG.GraphTrace (initialGraph input) h rs ∧
      guarded leftPath (graphView g (.inl ())) (.var 0) ∧
      ¬ guarded rightPath (graphView g (.inl ())) (.var 0) ∧
      ¬ guarded leftPath (graphView h (.inl ())) (.var 0) ∧
      guarded rightPath (graphView h (.inl ())) (.var 0) ∧
      (∀ r ∈ rows answer, guarded r.1 (graphView g (.inl ())) r.2 ∨
        guarded r.1 (graphView h (.inl ())) r.2) := by
  obtain ⟨u,one,lu⟩ : ∃ u, step (initial input) leftPath = some u ∧ u.erase = leftOnly := ⟨_,rfl,rfl⟩
  obtain ⟨v,two,rv⟩ : ∃ v, step (initial input) rightPath = some v ∧ v.erase = rightOnly := ⟨_,rfl,rfl⟩
  obtain ⟨g,ls,_,gl,gm⟩ := LampingProjection.realize_first closed one
  obtain ⟨h,rs,_,hr,hm⟩ := LampingProjection.realize_first closed two
  rw [lu] at gm
  rw [rv] at hm
  refine ⟨g,h,ls,rs,gl,hr,(StableTerminalObservations.guarded_matches gm).mpr rfl,
    fun h => (by decide : probe leftOnly rightPath ≠ some (.var 0)) ((StableTerminalObservations.guarded_matches gm).mp h),
    fun h => (by decide : probe rightOnly leftPath ≠ some (.var 0)) ((StableTerminalObservations.guarded_matches hm).mp h),
    (StableTerminalObservations.guarded_matches hm).mpr rfl,?_⟩
  have cover : (rows answer).all (fun r => (probe leftOnly r.1 == some r.2) || (probe rightOnly r.1 == some r.2)) = true := by decide
  intro r mem
  have atRow := List.all_eq_true.mp cover r mem
  rcases Bool.or_eq_true_iff.mp atRow with l | r
  · exact .inl ((StableTerminalObservations.guarded_matches gm).mpr (beq_iff_eq.mp l))
  · exact .inr ((StableTerminalObservations.guarded_matches hm).mpr (beq_iff_eq.mp r))

theorem result : input.NormalFormOf answer := by
  apply (StableTerminalObservations.normalForm_iff_graphRows closed _).mpr
  obtain ⟨g,h,ls,rs,gl,hr,_,_,_,_,cover⟩ := separate
  intro row mem
  exact (cover row mem).elim (fun l => ⟨g,ls,gl,l⟩) (fun r => ⟨h,rs,hr,r⟩)

end S8S10.PortOrigin.StableTerminalExample

