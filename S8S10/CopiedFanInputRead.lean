import S8S10.CopiedFanGraphWindow
import S8S10.FiniteBindingQuery

namespace S8S10.PortOrigin.CopiedFanInputRead

open ProducerBindingTransport (Key)
open SourceReportSchedules (Reports reader)
open Source (Addr)
open CommResidualPorts (candidates)
open CopiedFanReports (site)
open CopiedFanWindow (covers Window)
open FiniteBindingQuery (Query Observes scanWith)
open VariableHistorySeed (Certifies entries)
open VariablePortReference (owner)

def query (g : Net Tag) (k par : Key) (side : Bool) : Query :=
  ⟨[candidates g par.1 par.2 false side,candidates g par.1 par.2 true side],candidates g k.1 k.2⟩

theorem gate : FiniteBindingQuery.admissible (query g k par side) (owner s) = covers g par side s := rfl
theorem cells : FiniteBindingQuery.table (query g k par side) (owner s) = CommForkReport.table g k s := rfl

def check (t : Term) (g : Net Tag) (k : Key) (xs : List Addr) : Option (List FanJointWitness.Cells) := do
  let (par,side) ← site g k
  FiniteBindingQuery.scan t (query g k par side) xs

def computed : Reports := fun t g k xs w => ∃ tables, check t g k xs = some tables ∧ w ∈ tables

/-- The only graph witnesses are for the original variable addresses in
    the finite list of physical socket readings (two admission rows
    and four child cells, possibly overlapping). -/
def fromInput : Reports := fun t g k xs w => ∃ par side, site g k = some (par,side) ∧
  let q := query g k par side
  ∃ env, Certifies t (FiniteBindingQuery.needs q) env ∧
    ∃ tables, scanWith t q env xs = some tables ∧ w ∈ tables

theorem observes_iff (hit : site g k = some (par,side)) :
    Observes t (query g k par side) xs w ↔ CopiedFanWindow.reports t g k xs w := by
  constructor
  · rintro ⟨pre,tail,s,fin,len,ran,rest,yes,eq⟩
    exact ⟨par,side,s,hit,⟨pre,tail,fin,len,ran,rest,yes⟩,eq⟩
  · rintro ⟨p,b,s,other,⟨pre,tail,fin,len,ran,rest,yes⟩,eq⟩
    cases Option.some.inj (hit.symm.trans other)
    exact ⟨pre,tail,s,fin,len,ran,rest,yes,eq⟩

theorem computed_iff (ct : t.Closed) : computed t g k xs w ↔ CopiedFanWindow.reports t g k xs w := by
  cases name : site g k with
  | none =>
    constructor
    · rintro ⟨_,found,_⟩; simp [check,name] at found
    · rintro ⟨_,_,_,hit,_⟩; rw [name] at hit; contradiction
  | some val =>
    obtain ⟨par,side⟩ := val
    simpa [computed,check,name] using (FiniteBindingQuery.scan_iff (q := query g k par side) (xs := xs) (w := w) ct).trans (observes_iff name)

theorem graph_iff (ct : t.Closed) : fromInput t g k xs w ↔ CopiedFanWindow.reports t g k xs w := by
  constructor
  · rintro ⟨par,side,name,env,cert,found⟩
    exact (observes_iff name).mp ((FiniteBindingQuery.scanWith_iff ct cert).mp found)
  · intro rd
    have named := rd
    obtain ⟨par,side,_,hit,_⟩ := named
    exact ⟨par,side,hit,_,VariableHistorySeed.certify ct _,
      (FiniteBindingQuery.scan_iff ct).mpr ((observes_iff hit).mpr rd)⟩

/-- This equivalence needs no covering graph for an entire intermediate
    term. The native and graph-seeded reports still use the same decoded
    port candidates; coverage of all possible decoders is a separate issue. -/
theorem specification_iff (other : Reports) (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let R := reader (DescendantWindowSpec.add fromInput other)
    let S := reader (DescendantWindowSpec.add CopiedFanWindow.reports other)
    (ReachableSourceReference.Represents R ReachableSourceReference.closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) ↔
    (ReachableSourceReference.Represents S ReachableSourceReference.closedInputs o ∧ MeetsSpec (SourceTableReference.paired S) o B I phys F obs) := by
  have eq {t : Term} (ct : t.Closed) : reader (DescendantWindowSpec.add fromInput other) t =
      reader (DescendantWindowSpec.add CopiedFanWindow.reports other) t := by
    funext r p n xs w
    simp only [reader,DescendantWindowSpec.add,graph_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.CopiedFanInputRead
