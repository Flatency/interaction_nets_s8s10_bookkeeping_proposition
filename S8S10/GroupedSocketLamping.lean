import S8S10.GroupedSocketDomain

namespace S8S10.PortOrigin.GroupedSocketLamping

open FiniteSourceHistory (initial run)
open LambdaSocketRows (Row Answer now)
open GroupedLambdaSockets (At locate read reports)
open LampingCheckpointWires (inputWire after seed)
open GroupedSocketDomain (Along map_iff)
open SocketRowLamping (Read)
open SourceReportSchedules (Reports reader)
open SourceTableReference (paired)
open ReachableSourceReference (Represents closedInputs)

def Graph : GroupedLambdaSockets.Observation := fun t k xs i a =>
  ∃ pre rest s rows, xs = pre ++ rest ∧ run (initial t) pre = some s ∧ locate t s k i = some rows ∧
    Along (Read (after (inputWire t) (initial t) pre)) rows a

theorem graph_iff (ct : t.Closed) : Graph t k xs i a ↔ At t k xs i a := by
  constructor
  · rintro ⟨pre,rest,s,rs,eq,go,found,valid⟩
    exact ⟨pre,rest,s,rs,eq,go,found,(map_iff (r := Read (after (inputWire t) (initial t) pre)) (f := (now · s)) (fun row ans => SocketRowLamping.initial_read (row := row) (a := ans) ct go) rs a).mp valid⟩
  · rintro ⟨pre,rest,s,rs,eq,go,found,valid⟩
    exact ⟨pre,rest,s,rs,eq,go,found,(map_iff (r := Read (after (inputWire t) (initial t) pre)) (f := (now · s)) (fun row ans => SocketRowLamping.initial_read (row := row) (a := ans) ct go) rs a).mpr valid⟩

theorem projected (ct : t.Closed)
    (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (LampingProjection.encode t)).erase))
    (tr : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) g steps) :
    ∃ pre s, run (initial t) pre = some s ∧ ∀ qs u, run s qs = some u → ∀ rows a,
      Along (Read (after (seed s (LampingProjection.AccessBinds g.net (.inl ()))) s qs)) rows a ↔ read rows u = some a := by
  obtain ⟨pre,s,go,all⟩ := SocketRowLamping.projected_rows ct g tr
  exact ⟨pre,s,go,fun qs u tail rs ans => map_iff (all qs u tail) rs ans⟩

theorem reports_iff (ct : t.Closed) : reports Graph t g k xs w ↔ reports At t g k xs w := by
  simp only [reports,graph_iff ct]

theorem specification_iff (other : Reports) (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let R := reader (DescendantWindowSpec.add (reports Graph) other)
    let S := reader (DescendantWindowSpec.add (reports At) other)
    (Represents R closedInputs o ∧ MeetsSpec (paired R) o B I phys F obs) ↔
    (Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs) := by
  have same {t : Term} (ct : t.Closed) :
      reader (DescendantWindowSpec.add (reports Graph) other) t =
      reader (DescendantWindowSpec.add (reports At) other) t := by
    funext r p n xs w; simp only [reader,DescendantWindowSpec.add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => same ct),
    LampingCheckpointWires.transfer_closed (fun ct => (same ct).symm)⟩

end S8S10.PortOrigin.GroupedSocketLamping
