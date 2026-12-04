import S8S10.CopiedFanWindow

namespace S8S10.PortOrigin.CopiedFanGraphWindow

open SourceReportSchedules (Reports)
open CopiedFanReports (site)
open CopiedFanWindow (Window reports)
open CommResidualPorts (candidates)
open CommForkSpecification (graphTable)
open Lamping
open LampingProjection (encode AccessBinds)

/-- One actual Lamping endpoint at a covered source checkpoint. It is not
    required to replay the script which happened to produce a later report. -/
def Anchor (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Prop :=
  ∃ par side xs s, site g k = some (par,side) ∧ Window t g par side xs s ∧
    ∃ (z : AG.ActualNet (AG.Boundary (encode t))) (fs : List AG.Schema),
      AG.GraphTrace (AG.ActualNet.initial _) z fs ∧ AG.Matches z.net (.inl ()) (encode s.erase)

def graphs : Reports := fun t g k xs w =>
  ∃ par side, site g k = some (par,side) ∧ (∃ s, Window t g par side xs s) ∧
    ∃ ys u, Window t g par side ys u ∧
      ∃ (z : AG.ActualNet (AG.Boundary (encode t))) (fs : List AG.Schema),
        AG.GraphTrace (AG.ActualNet.initial _) z fs ∧ AG.Matches z.net (.inl ()) (encode u.erase) ∧
          w = graphTable g k u (AccessBinds z.net (.inl ()))

theorem graphs_iff (A : Placement) (ct : t.Closed) :
    graphs t (compileRoot A t) k xs w ↔ reports t (compileRoot A t) k xs w ∧ Anchor t (compileRoot A t) k := by
  constructor
  · rintro ⟨par,side,hit,win,ys,u,other,z,fs,tr,match_,rfl⟩
    have go := other
    obtain ⟨_,_,_,_,ran,_⟩ := go
    refine ⟨(CopiedFanWindow.reports_iff A ct hit).mpr ⟨win,?_⟩,⟨par,side,ys,u,hit,other,z,fs,tr,match_⟩⟩
    exact (CommForkSpecification.table_eq match_ ran).trans (CopiedFanWindow.determined A ct hit other)
  · rintro ⟨rd,par,side,ys,u,hit,other,z,fs,tr,match_⟩
    exact ⟨par,side,hit,((CopiedFanWindow.reports_iff A ct hit).mp rd).1,ys,u,other,z,fs,tr,match_,
      (CopiedFanWindow.audit A ct hit other match_ rd).1⟩

/-- Necessary and sufficient coverage obligation for replacing all native
    source reports of a compiled input by graph reports. Only one anchor
    per reportable key is needed; it can be shared by all source schedules. -/
theorem coverage_iff (A : Placement) (ct : t.Closed) :
    (∀ k xs w, reports t (compileRoot A t) k xs w ↔ graphs t (compileRoot A t) k xs w) ↔
      ∀ k, (∃ xs w, reports t (compileRoot A t) k xs w) → Anchor t (compileRoot A t) k := by
  constructor
  · rintro eq k ⟨xs,w,h⟩
    exact ((graphs_iff A ct).mp ((eq k xs w).mp h)).2
  · intro ok k xs w
    rw [graphs_iff A ct]
    exact ⟨fun h => ⟨h,ok k ⟨xs,w,h⟩⟩,And.left⟩

/-- A reachable graph for the first parent window covers every later
    subdivision of that column, even past further copies of the negative fan. -/
theorem along (A : Placement) (ct : t.Closed)
    (win : Window t (compileRoot A t) root side xs s)
    {z : AG.ActualNet (AG.Boundary (encode t))} (trace : AG.GraphTrace (AG.ActualNet.initial _) z fs)
    (matching : AG.Matches z.net (.inl ()) (encode s.erase))
    (path : CopiedFanWindow.Chain (compileRoot A t) root side k) :
    Anchor t (compileRoot A t) k ∧ ∀ ys w,
      reports t (compileRoot A t) k ys w ↔ graphs t (compileRoot A t) k ys w := by
  have anchor : Anchor t (compileRoot A t) k := by
    cases path with
    | first hit => exact ⟨_,_,xs,s,hit,win,z,fs,trace,matching⟩
    | next prev hit => exact ⟨_,_,xs,s,hit,(CopiedFanWindow.chain_window A ct prev win).2 _,z,fs,trace,matching⟩
  refine ⟨anchor,fun ys w => ?_⟩
  rw [graphs_iff A ct]
  exact ⟨fun h => ⟨h,anchor⟩,And.left⟩

/-- The uncovered semantic obligation is explicit. Once every reportable
    key has an actual graph anchor, source and graph readings in the public
    specification accept precisely the same reference and implementation. -/
theorem specification_of_coverage
    (cover : ∀ (t : Term), t.Closed → ∀ (A : Placement) k,
      (∃ xs w, reports t (compileRoot A t) k xs w) → Anchor t (compileRoot A t) k)
    (other : Reports) (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let D := SourceReportSchedules.reader (DescendantWindowSpec.add (CopiedFanSpecification.onInput reports) other)
    let R := SourceReportSchedules.reader (DescendantWindowSpec.add (CopiedFanSpecification.onInput graphs) other)
    (ReachableSourceReference.Represents D ReachableSourceReference.closedInputs o ∧ MeetsSpec (SourceTableReference.paired D) o B I phys F obs) ↔
    (ReachableSourceReference.Represents R ReachableSourceReference.closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) := by
  have same {t : Term} (ct : t.Closed) {g k xs w} : CopiedFanSpecification.onInput reports t g k xs w ↔
      CopiedFanSpecification.onInput graphs t g k xs w := by
    by_cases comp : compileRoot (SourcePlacementRecovery.fromGraph g) t = g
    · have eq := (coverage_iff (SourcePlacementRecovery.fromGraph g) ct).mpr (cover t ct _) k xs w
      rw [comp] at eq
      simpa only [CopiedFanSpecification.onInput,comp,true_and] using eq
    · simp [CopiedFanSpecification.onInput,comp]
  have eq {t : Term} (ct : t.Closed) : SourceReportSchedules.reader
      (DescendantWindowSpec.add (CopiedFanSpecification.onInput reports) other) t = SourceReportSchedules.reader
        (DescendantWindowSpec.add (CopiedFanSpecification.onInput graphs) other) t := by
    funext r p n xs w
    simp only [SourceReportSchedules.reader,DescendantWindowSpec.add,same ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.CopiedFanGraphWindow
