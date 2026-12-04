import S8S10.DescendantPortReport
import S8S10.LampingCheckpointWires

namespace S8S10.PortOrigin.DescendantWindowSpec

open Development (Marked)
open FiniteSourceHistory (initial run)
open VariablePortReference (Ports observe?)
open SourceReportSchedules (Reports reader)
open SourceTableSemantics (Justifies)
open ReachableSourceReference (Represents closedInputs)
open SourceTableReference (paired)

/-- The native producers and a source prefix must identify the four arms.
    The window is independent of the later suffix and of its answers. -/
abbrev Window := Term → Net Tag → ProducerBindingTransport.Key → List Source.Addr → Marked → Ports → Prop

def atWindow (W : Window) : Reports := fun t g k xs rows =>
  ∃ s p, run (initial t) xs = some s ∧ W t g k xs s p ∧ observe? p s = some rows

def atDescendants (W : Window) : Reports := fun t g k xs rows =>
  ∃ pre s p rest u, xs = pre ++ rest ∧ run (initial t) pre = some s ∧ W t g k pre s p ∧
    run s rest = some u ∧ DescendantPortReport.read p s rest = some rows

theorem rows_iff (ct : t.Closed) :
    (∃ xs, atDescendants W t g k xs rows) ↔ ∃ pre, atWindow W t g k pre rows := by
  constructor
  · rintro ⟨_,pre,s,p,rest,u,_,start,window,ran,seen⟩
    exact ⟨pre,s,p,start,window,((DescendantPortReport.read_iff ct start ran).mp seen).1⟩
  · rintro ⟨pre,s,p,start,window,seen⟩
    exact ⟨pre,pre,s,p,[],s,(List.append_nil _).symm,start,window,rfl,
      (DescendantPortReport.immediate ct start).mpr seen⟩

/-- Other contact kinds retain their existing interpretation. The actual
    reporting prefixes can change; the sets of complete tables do not. -/
def add (W : Reports) (other : Reports) : Reports := fun t g k xs rows =>
  W t g k xs rows ∨ other t g k xs rows

theorem justifies_eq (ct : t.Closed) : Justifies (reader (add (atDescendants W) other)) t =
    Justifies (reader (add (atWindow W) other)) t := by
  funext r p n d
  apply propext
  constructor
  · rintro ⟨xs,rows,⟨k,key,hit | extra⟩,choice⟩
    · obtain ⟨pre,first⟩ := (rows_iff ct).mp ⟨xs,hit⟩
      exact ⟨pre,rows,⟨k,key,Or.inl first⟩,choice⟩
    · exact ⟨xs,rows,⟨k,key,Or.inr extra⟩,choice⟩
  · rintro ⟨xs,rows,⟨k,key,hit | extra⟩,choice⟩
    · obtain ⟨pre,later⟩ := (rows_iff ct).mpr ⟨xs,hit⟩
      exact ⟨pre,rows,⟨k,key,Or.inl later⟩,choice⟩
    · exact ⟨xs,rows,⟨k,key,Or.inr extra⟩,choice⟩

theorem specification_iff (W : Window) (other : Reports) (o : Oracle)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound)
    (obs : ReferenceObservation) :
    let R := reader (add (atDescendants W) other)
    let S := reader (add (atWindow W) other)
    (Represents R closedInputs o ∧ MeetsSpec (paired R) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs) :=
  ⟨LampingCheckpointWires.transfer_justifies (fun ct => justifies_eq ct),
   LampingCheckpointWires.transfer_justifies (fun ct => (justifies_eq ct).symm)⟩

end S8S10.PortOrigin.DescendantWindowSpec
