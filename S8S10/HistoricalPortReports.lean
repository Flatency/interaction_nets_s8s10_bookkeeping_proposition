import S8S10.CofinalPortResiduals
import S8S10.ProducerEventFamilies
import S8S10.VariableHistorySeed

namespace S8S10.PortOrigin.HistoricalPortReports

open Lamping
open Lambda (ParallelHistory)
open Lambda.Labelled (LTerm)
open CofinalPortResiduals (Cut Replay graphWire)
open LampingPortContinuation (script)
open LampingPortContinuation renaming start → sourceLabel
open FiniteSourceHistory (run initial)
open CompletePortLamping (Ports PortMap ports table lexical)
open LampingReferenceFactor (GraphFor)
open Development (Mark)
open CheckpointPortDescendants (ancestor)
open LampingProjection (encode)
open Source (Addr)

/-- Proof-side evidence at the original source cut. One initial graph loop
    supplies the source owner; the nested copies come from the legal script. -/
def fromInput (c : Cut t) (x y : Mark) : Prop := ∃ st,
  VariableHistorySearch.walk (VariableHistorySearch.start t) c.steps = some st ∧
  ∃ h ∈ st.histories x, ∃ a, VariableHistorySeed.Loop t x.origin a ∧ VariableHistorySeed.transport h a = y

theorem fromInput_iff (ct : t.Closed) (c : Cut t) : fromInput c x y ↔ VariablePortReference.owner c.term x = some y := by
  obtain ⟨s,go,eq,valid⟩ := VariableHistorySearch.replay c.ran
  constructor
  · rintro ⟨u,found,h,mem,a,loop,called⟩
    cases Option.some.inj (found.symm.trans go)
    exact eq ▸ (VariableHistorySeed.wire_iff ct valid).mpr ⟨h,mem,a,loop,called⟩
  · intro known
    exact ⟨s,go,(VariableHistorySeed.wire_iff ct valid).mp (eq.symm ▸ known)⟩

def residual (c : Cut t) (xs : List Addr) (g : GraphFor t) (x y : Mark) : Prop :=
  ∃ v b, graphWire g v b ∧ ancestor c.term xs v = some x ∧ ancestor c.term xs b = some y

/-- Resolve a current descendant on the common graph. If the old variable
    has no descendants, fall back to its source cut. The choice of branch
    quantifies over all binders and is independent of the queried binder. -/
def binding (c : Cut t) (xs : List Addr) (g : GraphFor t) (x y : Mark) : Prop :=
  residual c xs g x y ∨ (¬ ∃ z, residual c xs g x z) ∧ fromInput c x y

theorem binding_iff (ct : t.Closed) (c : Cut t) (ran : run c.term xs = some u)
    (matching : AG.Matches g.net (.inl ()) (encode u.erase)) :
    binding c xs g x y ↔ VariablePortReference.owner c.term x = some y := by
  constructor
  · rintro (wire | ⟨_,prior⟩)
    · exact ((CofinalPortResiduals.surviving_iff ct c ran matching).mp wire).2
    · exact (fromInput_iff ct c).mp prior
  · intro actual
    by_cases exists_ : ∃ z, residual c xs g x z
    · obtain ⟨_,wire⟩ := exists_
      exact .inl ((CofinalPortResiduals.surviving_iff ct c ran matching).mpr
        ⟨((CofinalPortResiduals.surviving_iff ct c ran matching).mp wire).1,actual⟩)
    · exact .inr ⟨exists_,(fromInput_iff ct c).mpr actual⟩

noncomputable def read (c : Cut t) (suffix_ : List Addr) (g : GraphFor t) (p : Ports) :=
  table c.term (AddressWireTransport.atAddress c.term (binding c suffix_ g)) p

theorem at_cut (ct : t.Closed) (c : Cut t) (ran : run c.term xs = some u)
    {g : GraphFor t} (matching : AG.Matches g.net (.inl ()) (encode u.erase)) :
    AddressWireTransport.atAddress c.term (binding c xs g) = lexical c.term := by
  funext v a
  exact propext (AddressWireTransport.exact_at c.ran (fun _ _ => binding_iff ct c ran matching))

theorem read_eq (ct : t.Closed) (c : Cut t) (ran : run c.term xs = some u)
    {g : GraphFor t} (matching : AG.Matches g.net (.inl ()) (encode u.erase)) (p : Ports) :
    read c xs g p = table c.term (lexical c.term) p := by
  rw [read,at_cut ct c ran matching]

theorem cut_rows (ct : t.Closed) (reported : ProducerEventFamilies.reports t input k xs w) :
    ∃ P : PortMap, (P = ProducerPortFamilies.map ∨ P = ProducerCrossingPorts.map) ∧
      ∀ i, ∃ c : Cut t, c.steps <+: xs ∧ ∀ j, w i j =
        table c.term (lexical c.term) (ports P t input k c.steps c.term) i j := by
  rcases reported with old | ⟨_,crossing⟩
  · refine ⟨_,.inl rfl,fun i => ?_⟩
    obtain ⟨pre,rest,s,eq,ran,row⟩ := ProducerPortFamilies.row_origin ct old i
    exact ⟨⟨pre,s,ran⟩,⟨rest,eq.symm⟩,row⟩
  · obtain ⟨s,ran,rfl⟩ := (CompletePortLamping.reports_iff _ ct).mp crossing
    exact ⟨_,.inr rfl,fun _ => ⟨⟨xs,s,ran⟩,List.prefix_refl _,fun _ => rfl⟩⟩

/-- One actual graph extension for both rows, even when they were exposed
    at different cuts on the reporting script. Recovery on every further
    graph uses that graph's residual loops or the initial encoding. Every
    legal matching factorization gives the same entire ordered four lists. -/
theorem four_ports (ct : t.Closed) (pre : AG.GraphTrace (LampingReferenceFactor.initial t) g ss)
    (reported : ProducerEventFamilies.reports t input k xs w) :
    ∃ (P : PortMap) (cut : Bool → Cut t), (P = ProducerPortFamilies.map ∨ P = ProducerCrossingPorts.map) ∧
      (∀ i, (cut i).steps <+: xs) ∧ ∃ (h : GraphFor t) (ds : List AG.Schema), AG.GraphTrace g h ds ∧
      ∀ {z ts}, AG.GraphTrace h z ts → ∃ (b : LTerm) (x : ParallelHistory (sourceLabel t).erase b.erase),
        AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ((ss ++ ds) ++ ts) (sourceLabel t) b x ∧
        ∀ i, Nonempty (Replay (cut i) x) ∧ ∀ (r : Replay (cut i) x) j, w i j =
          read (cut i) (script r.tail) z (ports P t input k (cut i).steps (cut i).term) i j := by
  classical
  obtain ⟨P,which,atRow⟩ := cut_rows ct reported
  let cut := fun i => (atRow i).choose
  have cells (i : Bool) := (atRow i).choose_spec
  obtain ⟨h,ds,go,_,covers⟩ := CofinalPortResiduals.common ct pre [cut false,cut true]
  refine ⟨P,cut,which,fun i => (cells i).1,h,ds,go,?_⟩
  intro z ts later
  obtain ⟨b,x,proj,hit⟩ := covers later
  refine ⟨b,x,proj,fun i => ⟨hit (cut i) (by cases i <;> simp),?_⟩⟩
  intro r j
  obtain ⟨u,ran,eq⟩ := LampingProjection.replay_history (s := (cut i).term) r.tail.derivation.valid rfl
  have closed : Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  rw [read_eq ct _ ran (eq.symm ▸ (LampingRelativePortReplay.domain closed proj).matching)]
  exact (cells i).2 j

end S8S10.PortOrigin.HistoricalPortReports
