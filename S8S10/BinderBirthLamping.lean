import S8S10.BinderBirthRectangle
import S8S10.BinderSocketBirthReplay
import S8S10.SocketRowLamping

namespace S8S10.PortOrigin.BinderBirthLamping

open Development (Mark Marked)
open BinderSocketBirth (Pins Window)
open BinderBirthRectangle (table qualifies)
open LampingCheckpointWires (Wires after inputWire)
open FiniteSourceHistory (initial run step)
open VariablePortReference (owner)
open SourceReportSchedules (Reports reader)
open DescendantWindowSpec (add)
open ReachableSourceReference (Represents closedInputs)

/-- A specification can test an access in a reference graph. This does not
    grant the implementation a search of that graph during an interaction. -/
noncomputable def graphTable (p : Pins) (wire : Wires) : FanJointWitness.Cells := by
  classical exact table p fun x => p.accepts x && decide (wire x p.object)

theorem graphTable_eq (wires : ∀ x, wire x p.object ↔ owner s x = some p.object) :
    graphTable p wire = table p (qualifies p s) := by
  unfold graphTable
  apply congrArg (table p)
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [qualifies,wires]

/-- Start with any finite *actual* Lamping trace. One projected snapshot
    suffices for all later windows, including ones on a non-family-complete
    source suffix. There is no request to replay that suffix on the graph. -/
theorem projected (ct : t.Closed)
    (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (LampingProjection.encode t)).erase))
    (trace : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) g fs) :
    ∃ pre s, run (initial t) pre = some s ∧
      ∀ {qs u p cut z}, run s qs = some u → Window p u cut → step u cut = some z →
        graphTable p (after (LampingCheckpointWires.seed s (LampingProjection.AccessBinds g.net (.inl ()))) s qs)
          = p.after (owner z) := by
  obtain ⟨_,hist,s,_,_,start,_,_,_,edges⟩ := LampingProjection.project ct g trace
  refine ⟨_,s,start,?_⟩
  intro qs u p cut z suffix_ window fire
  have ran : run (initial t) (hist.derivation.paths.map LampingProjection.address ++ qs) = some u := by
    simp [FiniteSourceHistory.run_append,start,suffix_]
  rw [BinderBirthRectangle.factor ran window fire]
  apply graphTable_eq
  intro x
  apply LampingCheckpointWires.after_iff ct start suffix_
  intro y a
  simp only [LampingCheckpointWires.seed,edges,VariablePortReference.owner_iff start]

/-- Locate the native arms on the input of a genuine source redex. The
    negative tests only ask where each variable is, without querying its owner. -/
structure Geometry (p : Pins) (s : Marked) (cut : Source.Addr) where
  app : Mark
  body : Marked
  arg : Marked
  redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam p.caller body) arg)
  binder : ∃ q inner, RepeatedSource.markAt arg q = some p.object ∧ Source.subtermAt arg.erase q = some (.lam inner)
  rows : ∀ m ∈ p.rows, ∃ v, Source.subtermAt body.erase v = some (.var (v.count .body)) ∧ RepeatedSource.markAt body v = some m
  cols : ∀ x ∈ p.cols, ∃ q k, RepeatedSource.markAt arg q = some x ∧ Source.subtermAt arg.erase q = some (.var k)

theorem geometry_iff (ct : t.Closed) (start : run (initial t) pre = some s) :
    Nonempty (Geometry p s cut) ↔ Nonempty (Window p s cut) := by
  constructor
  · rintro ⟨w⟩
    refine ⟨⟨w.app,w.body,w.arg,w.redex,w.binder,w.rows,?_⟩⟩
    intro x col
    obtain ⟨q,k,atX,leaf⟩ := w.cols x col
    have syntax_ : Source.subtermAt s.erase cut = some (.app (.lam w.body.erase) w.arg.erase) := by
      rw [CompiledIdentityWindows.erased_subtree,w.redex]; rfl
    have live := VariableCopyBirth.var_iff.mpr
      ⟨_,_,(DynamicBinderPorts.under w.redex (.arg :: q)).trans atX,
        (LampingProjection.descend syntax_ (.arg :: q)).trans leaf⟩
    obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete start live
    obtain ⟨b,_,bound⟩ := real.sound ct
    exact ⟨q,k,atX,leaf,Option.isSome_iff_exists.mpr ⟨b,bound⟩⟩
  · rintro ⟨w⟩
    refine ⟨⟨w.app,w.body,w.arg,w.redex,w.binder,w.rows,?_⟩⟩
    intro x col
    obtain ⟨q,k,atX,leaf,_⟩ := w.cols x col
    exact ⟨q,k,atX,leaf⟩

/-- An input-graph formulation also works for those finite source histories
    that are unavailable as Lamping graph prefixes. -/
def reports : Reports := fun t g k xs w => ∃ p pre cut s,
  BinderSocketBirth.decode t g k = some p ∧ xs = pre ++ [cut] ∧ run (initial t) pre = some s ∧
  Nonempty (Geometry p s cut) ∧ w = graphTable p (after (inputWire t) (initial t) pre)

theorem input (ct : t.Closed) (ran : run (initial t) pre = some s) (w : Window p s cut)
    (fire : step s cut = some u) :
    graphTable p (after (inputWire t) (initial t) pre) = p.after (owner u) :=
  (graphTable_eq (fun _ => SocketRowLamping.binding ct ran)).trans (BinderBirthRectangle.factor ran w fire).symm

theorem reports_iff (ct : t.Closed) :
    reports t g k xs w ↔ BinderSocketBirth.reports t g k xs w := by
  constructor
  · rintro ⟨p,pre,cut,s,dec,rfl,start,geometry,rfl⟩
    obtain ⟨win⟩ := (geometry_iff ct start).mp geometry
    obtain ⟨u,fire⟩ := CompiledForkBeta.step_here win.redex
    exact ⟨p,pre,cut,s,u,dec,rfl,start,⟨win⟩,fire,input ct start win fire⟩
  · rintro ⟨p,pre,cut,s,u,dec,rfl,start,⟨win⟩,fire,rfl⟩
    exact ⟨p,pre,cut,s,dec,rfl,start,(geometry_iff ct start).mpr ⟨win⟩,(input ct start win fire).symm⟩

/-- Substituting access-path reports for this class of native fans preserves
    the public contract for each fixed oracle, observation and cost bound.
    Other sites may have any source reports at all. -/
theorem specification_iff (other : Reports) (obs : ReferenceObservation)
    (o : Oracle) (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let G := reader (add reports other)
    let S := reader (add BinderSocketBirth.reports other)
    (Represents G closedInputs o ∧ MeetsSpec (SourceTableReference.paired G) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (SourceTableReference.paired S) o B I phys F obs) := by
  dsimp only
  have eq {t : Term} (ct : t.Closed) : reader (add reports other) t = reader (add BinderSocketBirth.reports other) t := by
    funext r p n xs w
    simp only [reader,add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.BinderBirthLamping
