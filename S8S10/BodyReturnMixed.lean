import S8S10.ThreeCallsFrozenFamilies
import S8S10.BodyReturnDomain

namespace S8S10.PortOrigin.BodyReturnMixed

open ThreeCallsIncidence (term closed)
open ThreeCallsFrozenFamilies (eagerBody)
open PortDomainAdequacy (Exact)
open BodyReturnDomain (bodyDomain)
open RepresentativePortReplay (FamilyScript GraphWitness)
open Source (Addr)
open SourceTableSemantics (Fires)
open Development (Mark)

abbrev start := (ThreeCallsFrozenFamilies.result eagerBody).2

theorem prefixPath : Schedule.Trace (Fires (FamilyWitnessReference.reader BodyReturnPorts.pins) term)
    (ThreeCallsFrozenFamilies.result eagerBody).1 (refInit eagerBody term) start := by
  apply SourceTableSemantics.mono_trace _ (ThreeCallsFrozenFamilies.path eagerBody)
  rintro t r i j xs out ⟨k,name,p,found,rest⟩
  exact ⟨k,name,p,by simp [BodyReturnPorts.pins,found],rest⟩

private structure Observation where
  object : Mark
  widths : List (Option Nat)
  checked : Bool
  chosen : Option Bool
  deriving DecidableEq

private def inspect (m : PortOrigin.Trace.Move) : Option Observation := do
  let k ← ProducerBindingTransport.key start m.i m.j
  let p ← BodyReturnPorts.fromKey term start.initialNet k
  let widths := [false,true].flatMap fun i => [false,true].map fun j => (p.cells i j).map List.length
  return ⟨p.argBinder,widths,SourceSocketPins.check term p [[]] [],BindingChoice.select p.cells⟩

private def saw (call : Addr) : Observation :=
  ⟨⟨[.arg],[call]⟩,[2,0,0,2].map some,true,some true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exposures : (First.moves start.net).map inspect =
    [some (saw [.fn,.body,.arg,.arg,.fn]),some (saw [.fn,.body,.arg,.fn])] := by decide +kernel

/-- At either previously unsupported live pair, the application-return
    reader gives exact arm domains and a source beta window. Both cells
    off the diagonal have been checked, and both diagonal cells contain
    two wires. None of the premises contains a pairing bit. -/
theorem waiting (mem : m ∈ First.moves start.net) :
    ∃ k p r c owner body, ProducerBindingTransport.key start m.i m.j = some k ∧
      BodyReturnPorts.fromKey term start.initialNet k = some p ∧
      Exact (bodyDomain r c owner body) p ∧
      Source.subtermAt term owner.origin = some (.lam body) ∧ BodyReturnPorts.singleBinder body = true ∧
      GraphWitness term p [[],[]] ∧ BindingChoice.select p.cells = some true := by
  have seen := List.mem_map_of_mem (f := inspect) mem
  rw [exposures] at seen
  obtain ⟨x,hit,ok,sel⟩ : ∃ x, inspect m = some x ∧ x.checked = true ∧ x.chosen = some true := by
    rcases List.mem_cons.mp seen with h | rest
    · exact ⟨_,h,rfl,rfl⟩
    · exact ⟨_,List.mem_singleton.mp rest,rfl,rfl⟩
  obtain ⟨k,name,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,found,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  obtain ⟨l,_,rhs⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨n,_,inferred⟩ := Option.bind_eq_some_iff.mp rhs
  obtain ⟨row,col,owner,body,_,_,exact_,lex,owns,_⟩ := BodyReturnDomain.inferred_exact inferred
  have family : FamilyScript term [[],[]] :=
    CompleteFamilyScript.sound (rounds := [[[]],[[]]]) (by decide +kernel)
  exact ⟨k,p,row,col,owner,body,name,found,exact_,lex,owns,RepresentativePortReplay.of_one_script closed family
    (SourceSocketPins.witnessed (pre := [[]]) (cut := []) ok),sel⟩

end S8S10.PortOrigin.BodyReturnMixed
