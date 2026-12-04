import S8S10.ReplicaOperandPriorChoice
import S8S10.ReplicaOperandSourceTable

namespace S8S10.PortOrigin.ReplicaOperandMachine

open Schedule (Trace)
open SourceTableSemantics (Reader Compatible)

abbrev Read : Reader := SourceTableSemantics.union ReplicaSourceMachine.Read ReplicaOperandSourceTable.Read
abbrev Fires := SourceTableSemantics.Fires Read

theorem compatible : Compatible Read := ReplicaSourceMachine.compatible.union ReplicaOperandSourceTable.compatible

private theorem same (old : ReplicaSourceMachine.Read t r p n xs one)
    (fresh : ReplicaOperandSourceTable.Read t r p n ys two) : BindingChoice.select one = BindingChoice.select two := by
  obtain ⟨s,_,_,loc,_⟩ := fresh.2.2
  exact (ReplicaOperandPriorChoice.select loc old).trans (ReplicaOperandSourceTable.select fresh).symm

theorem coherent : SourceTableReference.Coherent Read := by
  rintro t r p n a b live ⟨xs,one,left,h⟩ ⟨ys,two,right,j⟩
  rcases left with l | l <;> rcases right with r | r
  · exact ReplicaSourceMachine.coherent live ⟨xs,one,l,h⟩ ⟨ys,two,r,j⟩
  · exact Option.some.inj (h.symm.trans ((same l r).trans j))
  · exact Option.some.inj (h.symm.trans ((same r l).symm.trans j))
  · exact Option.some.inj (h.symm.trans ((ReplicaOperandSourceTable.select l).trans
      ((ReplicaOperandSourceTable.select r).symm.trans j)))

theorem prior_trace (tr : Trace (ReplicaSourceMachine.Fires t) fs r u) : Trace (Fires t) fs r u :=
  SourceTableSemantics.mono_trace (P := ReplicaSourceMachine.Read) (Q := Read) (fun h => Or.inl h) tr

def search : SourceTableSearch.Search Read :=
  ReplicaSourceMachine.search.union ReplicaOperandSourceTable.search
    ReplicaSourceMachine.compatible ReplicaOperandSourceTable.compatible

theorem at_operand (src : r.source? = some t) (evidence : ReplicaOperandSourceTable.report r p n = some rows) :
    Read t r p n [] rows ∧ BindingChoice.select rows = some true ∧
      SourceTableReference.answer Read r p n = some true := by
  obtain ⟨xs,fresh⟩ := (ReplicaOperandSourceTable.report_iff src).mp evidence
  obtain rfl := fresh.1
  have seen : Read t r p n [] rows := Or.inr fresh
  have chosen := ReplicaOperandSourceTable.select fresh
  have why : SourceTableSemantics.Justifies Read t r p n true := ⟨[],rows,seen,chosen⟩
  exact ⟨seen,chosen,(SourceTableReference.answer_iff src).mpr
    ⟨why,fun other => Bool.noConfusion (coherent fresh.2.1 why other)⟩⟩

end S8S10.PortOrigin.ReplicaOperandMachine
