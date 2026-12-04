import S8S10.AffineReturnReference

namespace S8S10.PortOrigin.AffineReturnLamping

open SourceReportSchedules (Reports reader)
open FiniteSourceHistory (initial run)
open AffineOccurrenceTransport (affine)
open AffineReturnPorts (ports expose)
open ReachableSourceReference (Represents closedInputs)
open SourceTableReference (paired)

/-- Port addresses are determined at the copy window. The binding test for
    every arm uses the initial Lamping graph and the full finite source history. -/
def reports : Reports := fun t g k xs rows => ∃ f pre s c u rest,
  MultiOwnerBodyReturn.fromKey t g k = some f ∧ affine t pre = true ∧ run (initial t) pre = some s ∧
  expose f s = some (c,u) ∧ xs = pre ++ c :: rest ∧
  LampingCheckpointWires.reports (fun _ _ _ => some (ports f s)) t g k xs rows

/-- Neither side has to assume that a particular implementation provides
    correct keys, that any fan choice is valid, or that the source has an NF. -/
theorem reports_iff (ct : t.Closed) :
    reports t g k xs rows ↔ AffineReturnReference.reports t g k xs rows := by
  constructor
  · rintro ⟨f,pre,s,c,u,rest,key,ok,ran,win,rfl,graph⟩
    obtain ⟨p,z,dp,full_,seen⟩ := (LampingCheckpointWires.reports_iff ct).mp graph
    cases Option.some.inj dp
    obtain ⟨w,rfl⟩ := AffineReturnPorts.exposed win
    have tail : run u rest = some z := by simpa [FiniteSourceHistory.run_append,ran,run,w.fire] using full_
    exact ⟨f,pre,s,_,u,rest,z,key,ok,ran,win,rfl,tail,seen⟩
  · rintro ⟨f,pre,s,c,u,rest,z,key,ok,ran,win,rfl,tail,seen⟩
    obtain ⟨w,rfl⟩ := AffineReturnPorts.exposed win
    refine ⟨f,pre,s,_,u,rest,key,ok,ran,win,rfl,(LampingCheckpointWires.reports_iff ct).mpr ⟨_,z,rfl,?_,seen⟩⟩
    simp [FiniteSourceHistory.run_append,ran,run,w.fire,tail]

/-- Other sorts of native contacts may have any independent interpretation. -/
def alongside (other component : Reports) : Reports := fun t g k xs rows =>
  other t g k xs rows ∨ component t g k xs rows

theorem specification_iff (other : Reports) (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (physical : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let G := reader (alongside other reports)
    let S := reader (alongside other AffineReturnReference.reports)
    (Represents G closedInputs o ∧ MeetsSpec (paired G) o B I physical F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (paired S) o B I physical F obs) := by
  have same {t : Term} (ct : t.Closed) :
      reader (alongside other reports) t = reader (alongside other AffineReturnReference.reports) t := by
    funext r p n xs rows
    simp only [reader,alongside,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => same ct),
    LampingCheckpointWires.transfer_closed (fun ct => (same ct).symm)⟩

end S8S10.PortOrigin.AffineReturnLamping
