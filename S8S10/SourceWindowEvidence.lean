import S8S10.SourceWindowBinding
import S8S10.RepeatedLocalHistory

namespace S8S10.PortOrigin.SourceWindowBinding

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run step)

/-- Every observation is an actual marked subtree immediately after a
    contraction in this very script. Its remaining suffix must also be legal. -/
structure Recorded (source : Term) (moves : List Addr) (windows : List Marked) : Prop where
  legal : ∃ last, run (Development.run source []) moves = some last
  event : ∀ part ∈ windows, ∃ front p tail before after atPath,
    moves = front ++ p :: tail ∧ run (Development.run source []) front = some before ∧
    step before p = some after ∧ RepeatedLocalHistory.subtree after atPath = some part

theorem read_lexical (found : read source (some windows) pos neg = some wires) (member : wire ∈ wires) :
    ∃ part ∈ windows,
      Source.binderAt part.erase wire.occurrence = some wire.binder ∧
      RepeatedSource.markAt part [] = some wire.root := by
  unfold read at found
  obtain ⟨ts,eq,hit⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  obtain ⟨positive,_,ok⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨negative,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  repeat' (split at ok <;> try contradiction)
  cases ok
  obtain ⟨part,mem,h⟩ := List.mem_flatMap.mp member
  exact ⟨part,mem,lexical h⟩

/-- Locate a reported lexical wire inside a specific source event. The two
    endpoint addresses in the result are relative to the retained subtree. -/
theorem Recorded.witness (log : Recorded source moves windows)
    (found : read source (some windows) pos neg = some wires) (member : wire ∈ wires) :
    ∃ front p tail before after atPath part,
      moves = front ++ p :: tail ∧ run (Development.run source []) front = some before ∧
      step before p = some after ∧ RepeatedLocalHistory.subtree after atPath = some part ∧
      Source.binderAt part.erase wire.occurrence = some wire.binder ∧
      RepeatedSource.markAt part [] = some wire.root := by
  obtain ⟨part,mem,binding⟩ := read_lexical found member
  obtain ⟨_,_,_,_,_,_,eq,ran,beta,sub⟩ := log.event part mem
  exact ⟨_,_,_,_,_,_,part,eq,ran,beta,sub,binding⟩

end S8S10.PortOrigin.SourceWindowBinding
