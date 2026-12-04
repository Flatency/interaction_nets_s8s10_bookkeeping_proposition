import S8S10.ReplicaPriorChoice
import S8S10.ReplicaSourceTable
import S8S10.ExtendedSourceAudit
import S8S10.SourceTableSearch

namespace S8S10.PortOrigin.ReplicaSourceMachine

open Schedule (Trace)
open SourceTableSemantics (Reader Compatible)
open SourceTableSearch (Search)

abbrev Read : Reader := SourceTableSemantics.union ExtendedSourceMachine.Read ReplicaSourceTable.Read
abbrev Fires := SourceTableSemantics.Fires Read

theorem compatible : Compatible Read := ExtendedSourceMachine.compatible.union ReplicaSourceTable.compatible

private theorem overlap (old : ExtendedSourceMachine.Read t r p n xs one)
    (rep : ReplicaSourceTable.Read t r p n ys two) : BindingChoice.select one = BindingChoice.select two := by
  have sel := ReplicaSourceTable.select rep
  obtain ⟨_,_,s,_,loc,_⟩ := rep
  exact (ReplicaPriorChoice.select loc old).trans sel.symm

/-- The old and replica windows agree at every overlap, independently
    of a candidate oracle and of the chosen source development. -/
theorem coherent : SourceTableReference.Coherent Read := by
  rintro t r p n a b live ⟨xs,one,left,pick⟩ ⟨ys,two,right,sel⟩
  rcases left with old | rep <;> rcases right with prior | fresh
  · exact ExtendedSourceMachine.coherent live ⟨xs,one,old,pick⟩ ⟨ys,two,prior,sel⟩
  · exact Option.some.inj (pick.symm.trans ((overlap old fresh).trans sel))
  · exact Option.some.inj (pick.symm.trans ((overlap prior rep).symm.trans sel))
  · exact Option.some.inj (pick.symm.trans ((ReplicaSourceTable.select rep).trans ((ReplicaSourceTable.select fresh).symm.trans sel)))

theorem prior_trace (tr : Trace (ExtendedSourceMachine.Fires t) fs r u) : Trace (Fires t) fs r u :=
  SourceTableSemantics.mono_trace (P := ExtendedSourceMachine.Read) (Q := Read) (fun h => Or.inl h) tr

def priorSearch : Search ExtendedSourceMachine.Read := ⟨ExtendedSourceAudit.lookup,ExtendedSourceAudit.lookup_iff⟩

private def replicaSearch : Search ReplicaSourceTable.Read where
  lookup _ := ReplicaSourceTable.answer
  exact_iff := by
    intro A t k r p n b m ct pre
    rw [ReplicaSourceTable.answer_iff (RefState.source_of_steps ct pre)]
    constructor
    · rintro ⟨xs,rows,read,pick⟩
      exact ⟨xs,rows,by simp [read.1],read,pick⟩
    · rintro ⟨xs,rows,_,read,pick⟩
      exact ⟨xs,rows,read,pick⟩

def search : Search Read := priorSearch.union replicaSearch ExtendedSourceMachine.compatible ReplicaSourceTable.compatible

/-- Once a replica window is exposed, competing source defaults cannot
    alter its choice. The report includes the actual variable/binder marks. -/
theorem at_replica (src : r.source? = some t) (evidence : ReplicaSourceTable.report r p n = some rows) :
    Read t r p n [] rows ∧ BindingChoice.select rows = some false ∧
      SourceTableReference.answer Read r p n = some false := by
  obtain ⟨xs,rep⟩ := (ReplicaSourceTable.report_iff src).mp evidence
  obtain rfl := rep.1
  have seen : Read t r p n [] rows := Or.inr rep
  have sel := ReplicaSourceTable.select rep
  have why : SourceTableSemantics.Justifies Read t r p n false := ⟨[],rows,seen,sel⟩
  refine ⟨seen,sel,(SourceTableReference.answer_iff src).mpr ⟨why,?_⟩⟩
  intro wrong
  have impossible := coherent rep.2.1 why wrong
  contradiction

end S8S10.PortOrigin.ReplicaSourceMachine
