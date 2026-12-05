import S8S10.BodyReturnPublicCell
import S8S10.ReturnForkPartition

namespace S8S10.PortOrigin.BodyReturnCompiledSupport
open Development (Mark)
open MultiOwnerBodyReturn (ports arm Window)
open FiniteSourceHistory (initial run)
open BindingChoice (binding select)

/-- An occupied marked return cell requires a shared original use address.
This implication requires neither coverage nor a source-window hypothesis. -/
theorem address_of_cell (hit : binding (VariablePortReference.observe (ports f) u) i j) :
    binding (ReturnPortAgreement.cells f) i j := by
  change (!((ports f).cell u i j).isEmpty) = true at hit
  rw [Bool.not_eq_true'] at hit
  obtain ⟨⟨x,b⟩,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp hit
  obtain ⟨⟨row,col⟩,_⟩ := VariablePortReference.mem_cell.mp mem
  have rows : (ports f).positive.get i = arm f f.row i := by cases i <;> rfl
  have cols : (ports f).negative.get j = arm f f.col j := by cases j <;> rfl
  rw [rows,MultiOwnerBodyReturn.mem_arm] at row
  rw [cols,MultiOwnerBodyReturn.mem_arm] at col
  obtain ⟨m,p,_,hm,_,rfl⟩ := row
  obtain ⟨n,q,_,hn,_,eq⟩ := col
  have path : p = q := by
    simpa [Lineage.inserted,BodyReturnPorts.leafMark] using congrArg Mark.origin eq
  subst q
  have same := (CopiedSourceBinder.inserted_injective ..).mp eq
  subst n
  simp only [binding,ReturnPortAgreement.cells,Option.any_some,Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem,List.mem_filter,decide_eq_true_eq,
    AffineReturnPorts.sites,List.mem_map]
  exact ⟨m.origin,⟨m,hm,rfl⟩,m,hn,rfl⟩

/-- A successful genuine return decoder on a recovered compiler input
has one uniformly absent cell, across every marked snapshot. -/
theorem uniformly_missing
    (input : Readback.graphInput? (graphOf g) = some t)
    (decoded : MultiOwnerBodyReturn.fromKey t g k = some f) :
    ∃ i j, ∀ u, ¬ binding (VariablePortReference.observe (ports f) u) i j := by
  obtain ⟨i,j,empty⟩ := ReturnForkPartition.missing input decoded
  exact ⟨i,j,fun _ hit => empty (address_of_cell hit)⟩

theorem no_comm
    (input : Readback.graphInput? (graphOf g) = some t)
    (decoded : MultiOwnerBodyReturn.fromKey t g k = some f) :
    select (VariablePortReference.observe (ports f) u) ≠ some false := by
  intro pick
  obtain ⟨i,j,empty⟩ := uniformly_missing input decoded
  have fit := ((BindingChoice.select_eq_some_iff _ _).mp pick).2 false |>.mpr rfl
  exact empty u ((fit i j).mp (Patch.supports_comm i j))

/-- The entire original source-report branch cannot supply a COMM witness;
this quantifies every successful source script and observation. -/
theorem source_report_no_comm
    (input : Readback.graphInput? (graphOf g) = some t)
    (report : VariablePortReference.reports MultiOwnerBodyReturn.decode t g k ps rows) :
    select rows ≠ some false := by
  obtain ⟨p,u,decoded,_,seen⟩ := report
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp decoded
  obtain ⟨_,rfl⟩ := VariablePortReference.observed seen
  exact no_comm input found

/-- If the previous crossing hypotheses are realized in a compiler input,
their complete return table selects neither native patch. Confirmation
excludes public ANN, but another report must provide any public COMM. -/
theorem crossing_unselected (ct : t.Closed)
    (input : Readback.graphInput? (graphOf g) = some t)
    (decoded : MultiOwnerBodyReturn.fromKey t g k = some f)
    (ran : run (initial t) ps = some s) (w : Window f s u)
    (owned : BodyReturnPorts.singleBinder f.body = true)
    (row : m ∈ f.row.uses.get i) (col : m ∈ f.col.uses.get j) (off : i ≠ j) :
    select (VariablePortReference.observe (ports f) u) = none ∧
    ¬ SourceReportSchedules.Selects GeneralPortReference.meaning t g k true := by
  have reject := BodyReturnPublicCell.excludes_public_ann ct decoded ran w owned row col off
  refine ⟨Option.eq_none_iff_forall_ne_some.mpr ?_,reject⟩
  intro d pick
  cases d with
  | false => exact no_comm input decoded pick
  | true =>
    have leaf : ∃ p n, Source.subtermAt f.body p = some (.var n) := by
      have exists_ : ∀ body : Term, ∃ p n, Source.subtermAt body p = some (.var n) := by
        intro body
        induction body with
        | var n => exact ⟨[],n,rfl⟩
        | lam b ih => obtain ⟨p,n,h⟩ := ih; exact ⟨.body :: p,n,h⟩
        | app a b ih _ => obtain ⟨p,n,h⟩ := ih; exact ⟨.fn :: p,n,h⟩
      exact exists_ _
    obtain ⟨p,n,leaf⟩ := leaf
    have binding_ : binding (VariablePortReference.observe (ports f) u) i j := by
      change (!((ports f).cell u i j).isEmpty) = true
      rw [Bool.not_eq_true']
      exact List.isEmpty_eq_false_iff_exists_mem.mpr
        ⟨_,w.cell_at_return ran owned row col leaf⟩
    have fit := ((BindingChoice.select_eq_some_iff _ _).mp pick).2 true |>.mpr rfl
    exact off (by simpa only [Patch.supports_ann,beq_iff_eq] using (fit i j).mpr binding_)

/-- Even if some public branch supplies COMM, it cannot be this return
source-report branch. The public confirmation still ranges over every raw
report; no compatibility assumption is dropped here. -/
theorem public_comm_needs_other_report
    (input : Readback.graphInput? (graphOf g) = some t)
    (chosen : SourceReportSchedules.Selects GeneralPortReference.meaning t g k false) :
    ∃ ps rows, GeneralPortReference.raw t g k ps rows ∧ select rows = some false ∧
      ¬ VariablePortReference.reports MultiOwnerBodyReturn.decode t g k ps rows := by
  obtain ⟨ps,rows,report,choice⟩ := PositiveReportSupport.comm_iff.mp chosen
  exact ⟨ps,rows,report,choice,fun old => source_report_no_comm input old choice⟩

end S8S10.PortOrigin.BodyReturnCompiledSupport
