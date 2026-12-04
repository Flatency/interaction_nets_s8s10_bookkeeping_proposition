import S8S10.GroupedCopyHistory
import S8S10.GroupedRequestMachine
import S8S10.GroupedSourceBinding

namespace S8S10.PortOrigin.GroupedPhysicalObservation

open Development (Marked)
open GroupedRequestMachine (Node)
open GroupedRequestOrigins (Label)

/-- Decode both auxiliary origin groups from their actual resident records.
    The table is a proof-side observation, never an input to the rule. -/
def table (g : Net Node) (source : Term) (saved : List Marked) (p n : Nat) (i j : Bool) :
    Option (List SourceWindowBinding.Wire) := do
  let some (.core .dupPos a) := g.nodes.lookup p | none
  let some (.core .dupNeg b) := g.nodes.lookup n | none
  SourceWindowBinding.readGroups source saved (← Label.ports a i) (← Label.ports b j)

private theorem decoded (seen : table g source saved p n i j = some ws) :
    ∃ pos neg, SourceWindowBinding.readGroups source saved pos neg = some ws := by
  unfold table at seen
  repeat' (split at seen <;> try contradiction)
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨_,_,ok⟩

theorem lexical (seen : table g source saved p n i j = some ws) (mem : w ∈ ws) :
    ∃ part ∈ saved, Source.binderAt part.erase w.occurrence = some w.binder ∧
      RepeatedSource.markAt part [] = some w.root := by
  obtain ⟨_,_,ok⟩ := decoded seen
  exact SourceWindowBinding.group_lexical ok mem

/-- Recover an actual source beta and its saved subtree for every wire
    observed through a pair of resident machine records. -/
theorem source_step (log : SourceWindowBinding.Recorded source moves saved)
    (seen : table g source saved p n i j = some ws) (mem : w ∈ ws) :
    ∃ front cut tail before after path part,
      moves = front ++ cut :: tail ∧ FiniteSourceHistory.run (Development.run source []) front = some before ∧
      FiniteSourceHistory.step before cut = some after ∧ RepeatedLocalHistory.subtree after path = some part ∧
      Source.binderAt part.erase w.occurrence = some w.binder ∧ RepeatedSource.markAt part [] = some w.root := by
  obtain ⟨_,_,ok⟩ := decoded seen
  exact log.groupWitness ok mem

end S8S10.PortOrigin.GroupedPhysicalObservation
