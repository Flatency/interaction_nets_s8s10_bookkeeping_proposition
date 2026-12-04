import S8S10.PortDomainAdequacy
import S8S10.CompleteFamilyScript
import S8S10.ThreeCallSourceHistories

namespace S8S10.PortOrigin.PortDomainOmission

open Development (Mark)
open Source (Addr)
open CopyScopeHistory (Window)
open RepresentativePortReplay (GraphWitness FamilyScript)
open PortDomainAdequacy (trim trim_graph)

open ThreeCallsIncidence (term closed)
open ThreeCallSourceHistories (scope contact)

private def full := CopyScopeHistory.pins (scope [] false)
private def keptSide (j : Bool) (mx : Mark × Mark) := decide (mx.1 ∈ full.binders.get j)
private def fewer := trim full keptSide

/-- The same actual COMM site's full table and a table that omitted real
    candidates both have graph witnesses on exactly the same root beta.
    Only the full interpretation is admitted by the original port reader. -/
theorem omission (e : Bool) :
    GraphWitness term full [[]] ∧ GraphWitness term fewer [[]] ∧
    BindingChoice.select full.cells = some false ∧ BindingChoice.select fewer.cells = some true ∧
    ¬ SourceTableSemantics.Justifies CopyScopeHistory.reader term
      (contact e false).state (contact e false).positive (contact e false).negative true := by
  have family : FamilyScript term [[]] :=
    CompleteFamilyScript.sound (rounds := [[[]]]) (by decide +kernel)
  have graph := RepresentativePortReplay.of_one_script closed family (ThreeCallSourceHistories.cells false)
  exact ⟨graph,trim_graph closed graph keptSide,ThreeCallSourceHistories.selected false,by decide +kernel,
    fun h => Bool.noConfusion ((ThreeCallSourceHistories.actual_choice e false).mp h)⟩

/-- One genuine off-diagonal wire absent from the shorter table. Its
    lexical binding is present in every replay of the full family's
    history, including when the shortened table is checked on that graph. -/
theorem omitted_wire :
    let m : Mark := ⟨[.fn,.body,.fn],[]⟩
    let x : Mark := ⟨[.arg,.body,.arg],[]⟩
    (m,x) ∉ fewer.variables.get true ∧
    ∃ (v : Term) (h : Lamping.Lambda.ParallelHistory (LampingProjection.encode term) (LampingProjection.encode v)),
      Lamping.Lambda.CompleteDerivation h ∧ h.derivation.paths.map LampingProjection.address = [[]] ∧
      (∃ g, LampingProducerPorts.Replay h g) ∧
      ∃ (pre : List Addr) (s u : Development.Marked) (cut : Addr) (w : Window full s cut),
        FiniteSourceHistory.run (FiniteSourceHistory.initial term) pre = some s ∧
        FiniteSourceHistory.step s cut = some u ∧ ([[]] : List Addr) = pre ++ [cut] ∧
        ∀ g, LampingProducerPorts.Replay h g →
          LampingProjection.AccessBinds g.net (.inl ()) (w.varAt m x) (w.ownerAt m) ∧
          ∀ i j b use leaf, b ∈ fewer.binders.get i → (use,leaf) ∈ fewer.variables.get j →
            (LampingProjection.AccessBinds g.net (.inl ()) (w.varAt use leaf) (w.ownerAt b) ↔ use = b) := by
  let m : Mark := ⟨[.fn,.body,.fn],[]⟩
  let x : Mark := ⟨[.arg,.body,.arg],[]⟩
  obtain ⟨v,h,whole,seq,existsGraph,pre,s,u,cut,w,ran,step,paths,_,all⟩ := (omission false).1
  refine ⟨by decide +kernel,v,h,whole,seq,existsGraph,pre,s,u,cut,w,ran,step,paths,fun g rep => ?_⟩
  have wires := (all g rep).1
  exact ⟨(wires false true m m x (by decide +kernel) (by decide +kernel)).mpr rfl,
    fun i j b use leaf row col => wires i j b use leaf row (PortDomainAdequacy.kept col)⟩

end S8S10.PortOrigin.PortDomainOmission
