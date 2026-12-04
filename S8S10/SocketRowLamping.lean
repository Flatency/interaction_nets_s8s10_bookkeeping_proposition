import S8S10.SocketRowHistory
import S8S10.LambdaSocketGeometry

namespace S8S10.PortOrigin.SocketRowLamping

open LambdaSocketRows (Sockets Row Answer locate now)
open SocketRowHistory (At reports)
open LampingCheckpointWires (after inputWire)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner Ports)
open Source (Addr)
open Development (Mark Marked)

theorem binding (ct : t.Closed) (ran : run (initial t) ps = some s) :
    after (inputWire t) (initial t) ps x b ↔ owner s x = some b := by
  let p : Ports := ⟨⟨[x],[]⟩,⟨[x],[]⟩⟩
  have common : p.contains false false x := ⟨by simp [p,Branches.get],by simp [p,Branches.get]⟩
  have left := LampingCheckpointWires.input_cell (x := x) (b := b) (i := false) (j := false) ct ran p
  have right := VariablePortReference.mem_cell (p := p) (s := s) (i := false) (j := false) (x := x) (b := b)
  simpa only [common,true_and] using left.symm.trans right

def Read (w : LampingCheckpointWires.Wires) (row : Row) (a : Answer) :=
  ∃ value : Mark → Option Mark, (∀ x ∈ row.queries.all, ∃ b, w x b ∧ value x = some b) ∧
    row.filter (HistoryWireReference.table row.queries value) = some a

private theorem read_iff (ct : t.Closed) (ran : run (initial t) ps = some s)
    (wires : ∀ x b, w x b ↔ owner s x = some b) : Read w row a ↔ now row s = some a := by
  simp only [Read,now,Option.bind_eq_some_iff,HistoryWireReference.observe_iff ct ran]
  constructor
  · rintro ⟨v,valid,hit⟩
    refine ⟨_,⟨v,?_,rfl⟩,hit⟩
    intro x mem
    obtain ⟨b,wire,ok⟩ := valid x mem
    obtain ⟨h,real,name,lex⟩ := (HistoryWireReference.edge_iff ct ran).mpr ((wires _ _).mp wire)
    exact ⟨h,b,real,name,lex,ok⟩
  · rintro ⟨_,⟨v,valid,rfl⟩,hit⟩
    refine ⟨v,?_,hit⟩
    intro x mem
    obtain ⟨h,b,real,name,lex,ok⟩ := valid x mem
    exact ⟨b,(wires _ _).mpr ((HistoryWireReference.edge_iff ct ran).mp ⟨h,real,name,lex⟩),ok⟩

/-- One actual upstream graph trace yields one common source checkpoint for
    every later ordinary beta suffix, every row and its entire ordered list. -/
theorem projected_rows (ct : t.Closed)
    (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (LampingProjection.encode t)).erase))
    (trace : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) g steps) :
    ∃ pre s, run (initial t) pre = some s ∧
      ∀ qs u, run s qs = some u → ∀ row a,
        Read (after (LampingCheckpointWires.seed s (LampingProjection.AccessBinds g.net (.inl ()))) s qs) row a ↔
          now row u = some a := by
  obtain ⟨_,hist,s,_,_,start,_,_,_,edges⟩ := LampingProjection.project ct g trace
  refine ⟨_,s,start,fun qs u go row a => ?_⟩
  have ran : run (initial t) (hist.derivation.paths.map LampingProjection.address ++ qs) = some u := by
    simp [FiniteSourceHistory.run_append,start,go]
  apply read_iff ct ran (row := row) (a := a)
  intro x b
  apply LampingCheckpointWires.after_iff ct start go
  intro y z
  simp only [LampingCheckpointWires.seed,edges,VariablePortReference.owner_iff start]

theorem initial_read (ct : t.Closed) (ran : run (initial t) ps = some s) :
    Read (after (inputWire t) (initial t) ps) row a ↔ now row s = some a :=
  read_iff ct ran (fun _ _ => binding ct ran)

/-- Select source subtrees first. Obtain the owner of every candidate leaf
    from the input Lamping graph followed by the indicated substitutions. -/
def Graph : SocketRowHistory.Observation := fun t k xs i a =>
  ∃ pre rest s row, xs = pre ++ rest ∧ run (initial t) pre = some s ∧
    Nonempty (LambdaSocketGeometry.Domain t s k i row) ∧
    Read (after (inputWire t) (initial t) pre) row a

theorem graph_iff (ct : t.Closed) : Graph t k xs i a ↔ At t k xs i a := by
  have local_ {ps : List Addr} {s : Marked} (ran : run (initial t) ps = some s) (row : Row) :=
    read_iff (a := a) (row := row) ct ran (fun _ _ => binding ct ran)
  constructor
  · rintro ⟨pre,rest,s,row,eq,go,dom,cert⟩
    exact ⟨pre,rest,s,row,eq,go,LambdaSocketGeometry.locate_iff.mpr dom,(local_ go row).mp cert⟩
  · rintro ⟨pre,rest,s,row,eq,go,found,hit⟩
    exact ⟨pre,rest,s,row,eq,go,LambdaSocketGeometry.locate_iff.mp found,(local_ go row).mpr hit⟩

theorem reports_iff (ct : t.Closed) : reports Graph t g k xs rows ↔ reports At t g k xs rows := by
  simp only [reports,graph_iff ct]

open ReachableSourceReference (Represents closedInputs)
open SourceReportSchedules (Reports reader)
open SourceTableReference (paired)

/-- The two readings can be substituted inside the public specification,
    keeping any other meeting evidence, local implementation, and budget. -/
theorem specification_iff (other : Reports) (o : Oracle) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let R := reader (DescendantWindowSpec.add (reports Graph) other)
    let S := reader (DescendantWindowSpec.add (reports At) other)
    (Represents R closedInputs o ∧ MeetsSpec (paired R) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs) := by
  have same {t : Term} (ct : t.Closed) :
      reader (DescendantWindowSpec.add (reports Graph) other) t =
      reader (DescendantWindowSpec.add (reports At) other) t := by
    funext r p n xs rows
    simp only [reader,DescendantWindowSpec.add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => same ct),
    LampingCheckpointWires.transfer_closed (fun ct => (same ct).symm)⟩

end S8S10.PortOrigin.SocketRowLamping
