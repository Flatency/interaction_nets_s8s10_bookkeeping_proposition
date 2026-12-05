import S8S10.NativeCommD0Initial
import S8S10.GroupedSocketLamping
import S8S10.FirstForkCertificate

namespace S8S10.PortOrigin.NativeCommD0Grouped
open FiniteSourceHistory (initial run)
open NativeCommBodyFixture (key sockets)
open NativeAnnLastWitness (source s0)

private theorem unscoped {sh : GroupedLambdaSockets.Shell}
    (hit : GroupedLambdaSockets.unique t s ticket region = some sh) :
    sh ∈ GroupedLambdaSockets.shells t s ticket [] := by
  rcases sh with ⟨a,m,b⟩
  have mem : (a,m,b) ∈ GroupedLambdaSockets.shells t s ticket region := by
    rw [GroupedSocketDomain.unique_iff.mp hit]
    exact .head _
  exact GroupedSocketDomain.shell_iff.mpr ⟨by cases a <;> rfl,(GroupedSocketDomain.shell_iff.mp mem).2⟩

/-- Transfer an old scoped grouped wire into the sparse source relation.
The two marks are located independently; equality of physical IDs is unused. -/
theorem scoped_wire (ran : run (initial t) ps = some s)
    (hit : GroupedSocketDomain.Wire t s k i j h) :
    (h.varMark,h.binder) ∈ SparseGroupedSource.wires t s k i j := by
  obtain ⟨pt,pm,p,atP,nt,nm,n,atN,leaf,bind,owns⟩ := hit
  have hp := (GroupedSocketDomain.shell_iff.mp (unscoped atP)).2.1
  have hn := (GroupedSocketDomain.shell_iff.mp (unscoped atN)).2.1
  obtain ⟨q,idx,path,atV⟩ := leaf
  have pv : RepeatedSource.markAt s p.1 = some p.2.1 := by
    simpa using (DynamicBinderPorts.under hp []).trans (show RepeatedSource.markAt (.lam p.2.1 p.2.2) [] = some p.2.1 from rfl)
  have nv : RepeatedSource.markAt s (n.1 ++ h.path) = some h.varMark := by
    simpa [path,List.append_assoc] using (DynamicBinderPorts.under hn (.body :: q)).trans
      (by simpa using (DynamicBinderPorts.under atV []).trans (show RepeatedSource.markAt (.var h.varMark idx) [] = some h.varMark from rfl))
  obtain ⟨v,b,vr,br,lex⟩ := (VariablePortReference.owner_iff ran).mp owns
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
  have veq : v = n.1 ++ h.path := Option.some.inj
    ((SourceMarkWords.address_of_read free vr).symm.trans (SourceMarkWords.address_of_read free nv))
  have beq : b = p.1 := Option.some.inj
    ((SourceMarkWords.address_of_read free (bind ▸ br)).symm.trans (SourceMarkWords.address_of_read free pv))
  apply SparseGroupedSource.mem_wires.mpr
  exact ⟨pt,pm,nt,nm,p,unscoped atP,n,unscoped atN,bind,n.1 ++ h.path,
    (LambdaSocketGeometry.leaf_iff _).mpr ⟨q,idx,by simp [path,List.append_assoc],atV⟩,
    veq ▸ beq ▸ lex⟩

theorem no_graph_cross : ¬ PositiveReportSupport.OffDiagonal
    (GroupedLambdaSockets.reports GroupedSocketLamping.Graph) source s0.net key := by
  rintro ⟨ps,table,reported,i,j,off,occupied⟩
  obtain ⟨k,ans,_,found,_,seen,rfl⟩ := (GroupedSocketLamping.reports_iff NativeAnnLastWitness.closed).mp reported
  cases Option.some.inj (NativeCommBodyFixture.decoded.symm.trans found)
  obtain ⟨pre,rest,s,rs,_,ran,loc,read⟩ := seen i
  obtain ⟨h,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp occupied
  exact NativeCommBodyFixture.no_cross_wire off _ ⟨pre,s,ran,scoped_wire ran wire⟩
end S8S10.PortOrigin.NativeCommD0Grouped
