import S8S10.BodyReturnCopyCells
import S8S10.GeneralPortReference
import S8S10.CompleteKeyReferenceCore

namespace S8S10.PortOrigin.BodyReturnPublicCell
open MultiOwnerBodyReturn (Window ports)
open VariablePortReference (owner Ports observe)
open FiniteSourceHistory (initial run)

/-- Convert the existing source report to the existing input-graph checkpoint
report, using its proven lexical-wire characterization. -/
theorem checkpoint_of_source (ct : t.Closed)
    (report : VariablePortReference.reports D t g k xs rows) :
    LampingCheckpointWires.reports D t g k xs rows := by
  obtain ⟨p,u,decoded,ran,seen⟩ := report
  obtain ⟨covered,rfl⟩ := VariablePortReference.observed seen
  refine ⟨p,u,decoded,ran,owner u,?_,rfl⟩
  intro x mem
  obtain ⟨b,bound⟩ := Option.isSome_iff_exists.mp (covered x mem)
  let one : Ports := ⟨⟨[x],[x]⟩,⟨[x],[x]⟩⟩
  have hit : (x,b) ∈ one.cell u false false :=
    VariablePortReference.mem_cell.mpr ⟨by simp [one,Ports.contains,Branches.get],bound⟩
  exact ⟨b,((LampingCheckpointWires.input_cell ct ran one).mp hit).2,bound⟩

/-- Actual decoding and an actual input-side source window produce a report
in the full raw public union. Neither keys nor pairing bits are compared. -/
theorem raw_report (ct : t.Closed)
    (decoded : MultiOwnerBodyReturn.fromKey t g k = some f)
    (ran : run (initial t) ps = some s) (w : Window f s u)
    (owned : BodyReturnPorts.singleBinder f.body = true) :
    GeneralPortReference.raw t g k (ps ++ [w.cut]) (VariablePortReference.observe (ports f) u) := by
  have sourceReport := w.report_at_return ran owned
    (D := MultiOwnerBodyReturn.decode) (g := g) (k := k)
    (by simp [MultiOwnerBodyReturn.decode,decoded])
  have checkpoint := checkpoint_of_source ct sourceReport
  have early : BinderReturnReference.reports t g k (ps ++ [w.cut])
      (VariablePortReference.observe (ports f) u) :=
    .inr (.inl (.inl ⟨⟨f,decoded,ps,s,u,ran,⟨w⟩⟩,checkpoint⟩))
  exact .inl (.inl (.inl (.inl (.inl (.inl early)))))

private theorem exists_leaf (body : Term) :
    ∃ p n, Source.subtermAt body p = some (.var n) := by
  induction body with
  | var n => exact ⟨[],n,rfl⟩
  | lam body ih =>
    obtain ⟨p,n,h⟩ := ih
    exact ⟨.body :: p,n,h⟩
  | app f a ih _ =>
    obtain ⟨p,n,h⟩ := ih
    exact ⟨.fn :: p,n,h⟩

/-- One actual shared use on opposite arms supplies off-diagonal binding
in a legal public raw report, including when other raw reports are partial. -/
theorem crossing (ct : t.Closed)
    (decoded : MultiOwnerBodyReturn.fromKey t g k = some f)
    (ran : run (initial t) ps = some s) (w : Window f s u)
    (owned : BodyReturnPorts.singleBinder f.body = true)
    (row : m ∈ f.row.uses.get i) (col : m ∈ f.col.uses.get j) (off : i ≠ j) :
    PositiveReportSupport.OffDiagonal GeneralPortReference.raw t g k := by
  obtain ⟨p,n,leaf⟩ := exists_leaf f.body
  refine ⟨ps ++ [w.cut],VariablePortReference.observe (ports f) u,
    raw_report ct decoded ran w owned,i,j,off,?_⟩
  change (!((ports f).cell u i j).isEmpty) = true
  rw [Bool.not_eq_true']
  exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,w.cell_at_return ran owned row col leaf⟩

/-- This genuine report forbids confirmed ANN. It alone does not prove that
COMM is selected or that this source window exists at every native contact. -/
theorem excludes_public_ann (ct : t.Closed)
    (decoded : MultiOwnerBodyReturn.fromKey t g k = some f)
    (ran : run (initial t) ps = some s) (w : Window f s u)
    (owned : BodyReturnPorts.singleBinder f.body = true)
    (row : m ∈ f.row.uses.get i) (col : m ∈ f.col.uses.get j) (off : i ≠ j) :
    ¬ SourceReportSchedules.Selects GeneralPortReference.meaning t g k true := by
  intro picked
  exact (PositiveReportSupport.ann_iff.mp picked).2 (crossing ct decoded ran w owned row col off)
/-- The same exclusion at an actually named contact of the complete-key
public reader. Both names are recovered producer names, not ForkKey equality. -/
theorem excludes_lifted_contact (ct : t.Closed)
    (named : CompleteMeetingKeys.key t r positive negative = some full)
    (oldNamed : ProducerBindingTransport.key r positive negative = some k)
    (decoded : MultiOwnerBodyReturn.fromKey t r.initialNet k = some f)
    (ran : run (initial t) ps = some s) (w : Window f s u)
    (owned : BodyReturnPorts.singleBinder f.body = true)
    (row : m ∈ f.row.uses.get i) (col : m ∈ f.col.uses.get j) (off : i ≠ j) :
    ¬ SourceTableSemantics.Justifies
      (CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning))
      t r positive negative true := by
  have reject := excludes_public_ann ct decoded ran w owned row col off
  rintro ⟨xs,rows,read,choice⟩
  obtain ⟨other,hit,report⟩ := (CompleteKeyReference.report_iff named).mp read
  rw [oldNamed] at hit
  cases Option.some.inj hit
  exact reject ⟨xs,rows,report,choice⟩

end S8S10.PortOrigin.BodyReturnPublicCell
