import S8S10.HistoricalPortReports
import S8S10.GroupedProducerReports

namespace S8S10.PortOrigin.HistoricalPinWindows

open Lamping
open CompleteKeyReference (Reports reader)
open CofinalPortResiduals (Cut Replay)
open LampingPortContinuation (script)
open LampingPortContinuation renaming start → sourceLabel
open LampingReferenceFactor (GraphFor)
open FiniteSourceHistory (run initial step)
open Development (Mark Marked)
open CopyScopeHistory (Window Pins)
open Source (Addr)
open FanJointWitness (Cells)

abbrev Edges := Addr → Addr → Prop

/-- Final observations use the actual later graph for surviving variables
    and the initial graph plus its source prefix for erased ones. -/
def Checks (c : Cut t) (collect : Edges → Cells) (w : Cells) : Prop :=
  ∀ {g ss}, AG.GraphTrace (LampingReferenceFactor.initial t) g ss →
    ∃ (h : GraphFor t) (ds : List AG.Schema), AG.GraphTrace g h ds ∧
      ∀ {z ts}, AG.GraphTrace h z ts →
        ∃ (b : Lambda.Labelled.LTerm) (whole : Lambda.ParallelHistory (sourceLabel t).erase b.erase),
          AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ((ss ++ ds) ++ ts) (sourceLabel t) b whole ∧
          Nonempty (Replay c whole) ∧ ∀ r : Replay c whole,
            collect (AddressWireTransport.atAddress c.term (HistoricalPortReports.binding c (script r.tail) z)) = w

private theorem at_graph (ct : t.Closed) {c : Cut t}
    {b : Lambda.Labelled.LTerm} {whole : Lambda.ParallelHistory (sourceLabel t).erase b.erase}
    (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss (sourceLabel t) b whole)
    (r : Replay c whole) :
    AddressWireTransport.atAddress c.term (HistoricalPortReports.binding c (script r.tail) g) = CompletePortLamping.lexical c.term := by
  obtain ⟨u,ran,enc⟩ := LampingProjection.replay_history (s := c.term) r.tail.derivation.valid rfl
  have closed : Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  exact HistoricalPortReports.at_cut ct c ran (enc.symm ▸ (LampingRelativePortReplay.domain closed proj).matching)

theorem checks_iff (ct : t.Closed) (c : Cut t) (collect : Edges → Cells) :
    Checks c collect w ↔ collect (CompletePortLamping.lexical c.term) = w := by
  constructor
  · intro checks
    obtain ⟨h,_,_,all_⟩ := checks (g := LampingReferenceFactor.initial t) (.iso (.refl _))
    obtain ⟨_,whole,proj,⟨r⟩,hits⟩ := all_ (z := h) (.iso (.refl _))
    simpa only [at_graph ct proj r] using hits r
  · intro expected g ss pre
    obtain ⟨h,ds,path,_,after⟩ := CofinalPortResiduals.common ct pre [c]
    refine ⟨h,ds,path,?_⟩
    intro z ts more
    obtain ⟨b,x,proj,possible⟩ := after more
    exact ⟨b,x,proj,possible c (.head _),fun r => by rw [at_graph ct proj r]; exact expected⟩

/-- Keep the input order of the two groups as well as every successful
    dynamic mark pair. Only the test of lexical incidence is replaceable. -/
noncomputable def collect (win : Window p s cut) (u : Marked) (links : Edges) : Cells := by
  classical
  exact fun i j => some <| (p.probes i j).filterMap fun (b,v,x) =>
    if links (win.varAt v x) (win.ownerAt b) then
      LampingSourceTableReader.markedPair u (win.varAt v x,win.ownerAt b) else none

private theorem at_source (win : Window p s cut) (u : Marked) :
    collect win u (CompletePortLamping.lexical u) = win.observe u := by
  funext i j
  apply congrArg some
  apply congrArg (fun f => (p.probes i j).filterMap f)
  funext ⟨b,v,x⟩
  by_cases edge : Source.binderAt u.erase (win.varAt v x) = some (win.ownerAt b)
  · simp [Window.sample,CompletePortLamping.lexical,guard,edge]
  · simp [Window.sample,CompletePortLamping.lexical,guard,edge,bind,Option.bind]

def window (p : Pins) (t : Term) (xs : List Addr) (w : Cells) : Prop :=
  ∃ (pre : List Addr) (s : Marked) (cut : Addr) (u : Marked) (win : Window p s cut)
    (ran : run (initial t) xs = some u),
    run (initial t) pre = some s ∧ step s cut = some u ∧ xs = pre ++ [cut] ∧
    Checks ⟨xs,u,ran⟩ (collect win u) w

theorem window_iff (ct : t.Closed) : window p t xs w ↔ CopyScopeHistory.developed p t xs w := by
  constructor
  · rintro ⟨pre,s,cut,u,win,ran,go,at_,path,checks⟩
    have eq := (checks_iff ct _ _).mp checks
    exact ⟨pre,s,cut,u,win,go,at_,path,(at_source win u) ▸ eq.symm⟩
  · rintro ⟨pre,s,cut,u,win,go,at_,rfl,rfl⟩
    have ran : run (initial t) (pre ++ [cut]) = some u := by simp [FiniteSourceHistory.run_append,run,go,at_]
    exact ⟨pre,s,cut,u,win,ran,go,at_,rfl,(checks_iff ct _ _).mpr (at_source win u)⟩

def reports : Reports := fun t g k xs w =>
  ProducerEventFamilies.reports t g k xs w ∨ ∃ p, GroupedProducerReports.pins t g k = some p ∧ window p t xs w

theorem reports_iff (ct : t.Closed) : reports t g k xs w ↔ GroupedProducerReports.reports t g k xs w := by
  unfold reports GroupedProducerReports.reports
  exact or_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ => window_iff ct)

private theorem same :
    ReachablePortAgreement.Same (reader reports) (reader GroupedProducerReports.reports) ReachableSourceReference.closedInputs := by
  intro site d
  change SourceTableSemantics.Justifies _ _ _ _ _ d ↔ SourceTableSemantics.Justifies _ _ _ _ _ d
  unfold SourceTableSemantics.Justifies reader
  simp only [reports_iff site.allowed]

theorem contract_iff (obs : ReferenceObservation) :
    CompleteKeySpecification.Contract reports obs ↔ CompleteKeySpecification.Contract GroupedProducerReports.reports obs := by
  rw [← CompleteKeySpecification.specification,← CompleteKeySpecification.specification]
  exact exists_congr fun _ => ReachablePortAgreement.reference same

theorem implementation_iff (o : Oracle) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (ReachableSourceReference.Represents (reader reports) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
    (ReachableSourceReference.Represents (reader GroupedProducerReports.reports) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader GroupedProducerReports.reports)) o B I phys F obs) :=
  ReachablePortAgreement.implementation same

end S8S10.PortOrigin.HistoricalPinWindows
