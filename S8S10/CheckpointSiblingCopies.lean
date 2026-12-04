import S8S10.LampingCheckpointWires
import S8S10.HistoryWireExample

namespace S8S10.PortOrigin.CheckpointSiblingCopies

open HistoryWireExample
open FiniteSourceHistory (initial run)
open Development (Mark)
open LampingCheckpointWires (seed after)
open LampingProjection (encode AccessBinds)

/-- Replay the outer beta once. In either copy take only its inner beta,
    leaving the other redex untouched. Query the graph *before* this
    second beta. The untouched occurrence survives, the contracted use is
    gone and the new occurrence belongs to its own copy of lambda z. -/
theorem one_copy :
    ∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode term)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode term)) g ∧
      ∀ side : Bool,
        let E := after (seed mid (AccessBinds g.net (.inl ()))) mid [target side]
        (∀ b, E (actual side).variable b ↔ b = binder side) ∧
        (∀ b, E (Lineage.inserted (use (!side)) ⟨z,[]⟩) b ↔ b = binder (!side)) ∧
        (∀ b, ¬ E (Lineage.inserted (use side) x) b) ∧ binder side ≠ binder (!side) := by
  have root : run (initial term) [[]] = some mid := (Option.some_get _).symm
  have family : RepresentativePortReplay.FamilyScript term [[]] :=
    CompleteFamilyScript.sound (rounds := [[[]]]) (by decide +kernel)
  obtain ⟨g,reach,all_⟩ := LampingCheckpointWires.family_checkpoint closed family root
  refine ⟨g,reach,fun side => ?_⟩
  have suffix_ : run mid [target side] = some (reduced side) := (Option.some_get _).symm
  have new_ : VariablePortReference.owner (reduced side) (actual side).variable = some (binder side) := by
    cases side <;> decide +kernel
  have old : VariablePortReference.owner (reduced side) (Lineage.inserted (use (!side)) ⟨z,[]⟩) =
      some (binder (!side)) := by cases side <;> decide +kernel
  have gone : VariablePortReference.owner (reduced side) (Lineage.inserted (use side) x) = none := by
    cases side <;> decide +kernel
  dsimp only
  refine ⟨fun b => ?_,fun b => ?_,fun b => ?_,?_⟩
  · rw [all_ _ _ suffix_,new_,Option.some.injEq,eq_comm]
  · rw [all_ _ _ suffix_,old,Option.some.injEq,eq_comm]
  · simp [all_ _ _ suffix_,gone]
  · cases side <;> decide +kernel

end S8S10.PortOrigin.CheckpointSiblingCopies
