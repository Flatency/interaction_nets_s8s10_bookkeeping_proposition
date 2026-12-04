import S8S10.GateOperandSource
import S8S10.SparseForkSeparation

namespace S8S10.PortOrigin.OperandForkSeparation

open GroupedLambdaSockets (Sockets)
open SparseForkSeparation (Compatible separated)
open FiniteSourceHistory (initial run)

/-- A variable seen inside an operand has both the candidate binder and the
    application on its path from the root, so their required uses cannot
    belong to different arms of a single original fork. -/
theorem necessary (ran : run (initial t) ps = some s) (mem : z ∈ GateOperandSource.wires t s k i j) :
    ∃ pt ∈ k.positive.get i, ∃ nt ∈ k.negative.get j, Compatible t pt nt := by
  rcases z with ⟨x,b⟩
  obtain ⟨pt,hp,nt,hn,p,pm,a,am,rfl,v,leaf,lex⟩ := GateOperandSource.mem_wires.mp mem
  obtain ⟨_,atP,acceptP⟩ := GroupedSocketDomain.shell_iff.mp pm
  obtain ⟨⟨f,atA⟩,acceptN⟩ := GateOperandSource.application_iff.mp am
  have mp : RepeatedSource.markAt s p.1 = some p.2.1 := by
    simpa using (DynamicBinderPorts.under atP []).trans (show RepeatedSource.markAt (.lam p.2.1 p.2.2) [] = some p.2.1 from rfl)
  have ma : RepeatedSource.markAt s a.1 = some a.2.1 := by
    simpa using (DynamicBinderPorts.under atA []).trans (show RepeatedSource.markAt (.app a.2.1 f a.2.2) [] = some a.2.1 from rfl)
  obtain ⟨_,q,bpath,_,_⟩ := LexicalSubterm.binder_iff.mp lex
  obtain ⟨r,_,vpath,_⟩ := (LambdaSocketGeometry.leaf_iff _).mp leaf
  exact ⟨pt,hp,nt,hn,SparseForkSeparation.comparable ran mp ma acceptP acceptN
    (v := v) ⟨.body :: q,bpath.symm⟩ ⟨.arg :: r,by simpa using vpath.symm⟩⟩

theorem no_cross {D : GateOperandSource.Decoder} (dec : D g key = some k)
    (split : ∀ i j, i ≠ j → separated t k i j = true) :
    ¬ PositiveReportSupport.OffDiagonal (GateOperandSource.reports D) t g key := by
  intro obs
  obtain ⟨_,_,ran,i,j,ne,_,mem⟩ := (GateOperandSource.off_iff dec).mp obs
  obtain ⟨p,hp,n,hn,compat⟩ := necessary ran mem
  exact (SparseForkSeparation.clash_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (split i j ne) p hp) n hn)) compat

end S8S10.PortOrigin.OperandForkSeparation
