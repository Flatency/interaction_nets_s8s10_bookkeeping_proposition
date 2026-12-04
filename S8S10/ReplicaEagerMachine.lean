import S8S10.ReplicaOperandStrictExample
import S8S10.LastBranchSourceCoverage

namespace S8S10.PortOrigin.ReplicaEagerMachine

open SourceTableSemantics (Reader Compatible)
open Schedule (Trace)

abbrev Read : Reader := SourceTableSemantics.union ReplicaOperandMachine.Read LastCopyEagerContact.Read
abbrev Fires := SourceTableSemantics.Fires Read

theorem compatible : Compatible Read := ReplicaOperandMachine.compatible.union LastCopyEagerContact.compatible

def search : SourceTableSearch.Search Read :=
  ReplicaOperandMachine.search.union LastCopyEagerContact.search ReplicaOperandMachine.compatible LastCopyEagerContact.compatible

/-- An eager contact's negative principal is born from copying a lambda
    or an APP. This excludes a compiler fork and the replica COMM. At a
    possible operand overlap both source windows select ANN. -/
private theorem overlap (eager : LastCopyEagerContact.Read t r p n xs one)
    (other : ReplicaOperandMachine.Read t r p n ys two) : BindingChoice.select two = some true := by
  obtain ⟨c,d,_,found,_⟩ := eager
  obtain ⟨_,s,_,neg,_⟩ := LastCopyEagerContact.located found
  rcases other with ((((old | group) | operand) | replica) | child)
  · exact (LastCopyEagerContact.prior_excluded found old).elim
  · obtain ⟨_,loc,_⟩ := GroupedForkRead.value group
    have eq := Option.some.inj (neg.symm.trans loc.negative)
    cases c <;> cases eq
  · exact GroupedOperandRead.select operand
  · obtain ⟨_,_,_,_,loc,_⟩ := replica
    have eq := Option.some.inj (neg.symm.trans (ReplicaContact.locate_iff.mp loc).2)
    cases c <;> cases (SocketCausality.Tree.output.inj eq).1
  · exact ReplicaOperandSourceTable.select child

private theorem ann (eager : LastCopyEagerContact.Read t r p n xs table) : BindingChoice.select table = some true := by
  obtain ⟨_,_,_,_,_,total,rfl⟩ := eager
  exact LastCopyEagerContact.choice total

theorem coherent : SourceTableReference.Coherent Read := by
  rintro t r p n a b live ⟨xs,one,left,sel⟩ ⟨ys,two,right,pick⟩
  rcases left with old | eager <;> rcases right with prior | app
  · exact ReplicaOperandMachine.coherent live ⟨xs,one,old,sel⟩ ⟨ys,two,prior,pick⟩
  · exact Option.some.inj (sel.symm.trans ((overlap app old).trans ((ann app).symm.trans pick)))
  · exact Option.some.inj (sel.symm.trans ((ann eager).trans ((overlap eager prior).symm.trans pick)))
  · exact Option.some.inj (sel.symm.trans ((ann eager).trans ((ann app).symm.trans pick)))

theorem replica_prefix (path : Trace (ReplicaOperandMachine.Fires t) fs r u) : Trace (Fires t) fs r u :=
  SourceTableSemantics.mono_trace (P := ReplicaOperandMachine.Read) (Q := Read) Or.inl path

private theorem includes (read : LastCopyEagerContact.extended t r p n xs table) : Read t r p n xs table := by
  rcases read with old | app
  · exact .inl (.inl (.inl (.inl (.inl old))))
  · exact .inr app

/-- No new schedules appear on the eight previously certified markings:
    every justified enlarged-reader trace still runs on the local machine. -/
theorem last_copy_prefixes (A : Placement) (cs : List Charge) (h : Graph (LocalFanPatch.Node LastBranchDecision.Request)) :
    Trace (Fire (LocalFanPatch.machine LocalFanPatch.lastBranch)) cs
      (graphOf ((LocalFanPatch.implementation LocalFanPatch.lastBranch).initial A LastCopyCollision.source)) h ↔
    ∃ fs r, Trace (Fires LastCopyCollision.source) fs (refInit A LastCopyCollision.source) r ∧
      cs = fs.map GroupedReferenceProjection.charge ∧ graphOf (LocalFanPatch.decode LocalFanPatch.lastBranch r) = h := by
  rw [LastBranchSourceCoverage.prefixes]
  constructor
  · rintro ⟨fs,r,path,fees,rep⟩
    exact ⟨fs,r,SourceTableSemantics.mono_trace (P := LastCopyEagerContact.extended) (Q := Read) includes path,fees,rep⟩
  · rintro ⟨fs,r,path,fees,rep⟩
    have ct := LastCopyCollision.closed
    have native := ((SourceTableSemantics.explained_iff compatible ct (.nil (s := refInit A _))).mp path).1
    refine ⟨fs,r,SourceTableNativeCoverage.suffix LastCopyEagerContact.extended_compatible ct ?_ .nil native,fees,rep⟩
    intro hs v p n prior live
    have pre := ((SourceTableSemantics.explained_iff LastCopyEagerContact.extended_compatible ct
      (.nil (s := refInit A _))).mp prior).1.steps
    have hit := ((LastBranchSourceCoverage.coverage A).1 1).mpr (by decide) pre live
    obtain ⟨xs,rows,_,read,pick⟩ := (LastCopyEagerContact.extendedSearch.exact_iff ct pre).mp hit
    exact ⟨_,xs,rows,read,pick⟩

end S8S10.PortOrigin.ReplicaEagerMachine
