import S8S10.CommForkHistories

namespace S8S10.PortOrigin.CommForkSpecification

open Lamping
open Source (Addr)
open FiniteSourceHistory (initial run step)
open ProducerBindingTransport (Key)
open SourceReportSchedules (Reports reader)
open ReachableSourceReference (Represents closedInputs)
open LampingProjection (encode AccessBinds)
open LampingCheckpointWires (seed)
open CommForkRecognition (site check)
open CommForkHistories (Window)
open DescendantWindowSpec (add)

/-- The graph-side observation filters the entire list of source candidates
    by access paths on a single indexed graph, in native arm order. -/
noncomputable def graphTable (g : Net Tag) (k : Key) (s : Development.Marked)
    (access : Addr → Addr → Prop) : FanJointWitness.Cells := by
  classical
  exact fun i j => (CommResidualPorts.candidates g k.1 k.2 i j).map fun ws =>
    ws.filter fun (x,b) => decide (seed s access x b)

theorem table_eq {z : AG.ActualNet (AG.Boundary (encode t))}
    (match_ : AG.Matches z.net (.inl ()) (encode s.erase)) (go : run (initial t) ps = some s) :
    graphTable g k s (AccessBinds z.net (.inl ())) = CommForkReport.table g k s := by
  classical
  have pred (pair : Development.Mark × Development.Mark) :
      decide (seed s (AccessBinds z.net (.inl ())) pair.1 pair.2) =
        (VariablePortReference.owner s pair.1 == some pair.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq,seed,LampingProjection.accessBinds_iff _ _ match_,VariablePortReference.owner_iff go]
  funext i j
  cases pick : CommResidualPorts.candidates g k.1 k.2 i j with
  | none => simp [graphTable,CommForkReport.table,CommResidualPorts.read,pick]
  | some ws =>
    simp only [graphTable,CommForkReport.table,CommResidualPorts.read,pick,Option.map_some,Option.some.injEq]
    exact congrArg (fun f => ws.filter f) (funext pred)

def graphs : Reports := fun t g k xs w => ∃ a s, site k = some a ∧ check g t a = true ∧
  step (initial t) a.cut = some s ∧ (∃ u, Window t a.cut xs u) ∧
  ∃ (z : AG.ActualNet (AG.Boundary (encode t))) (ss : List AG.Schema),
    LampingProjection.FirstExposure (encode t) (a.cut.map LampingProjection.direction) z ss ∧
    AG.GraphTrace (AG.ActualNet.initial (encode t)) z ss ∧ AG.Matches z.net (.inl ()) (encode s.erase) ∧
    w = graphTable g k s (AccessBinds z.net (.inl ()))

theorem graphs_iff (ct : t.Closed) : graphs t g k xs w ↔ CommForkHistories.reports t g k xs w := by
  constructor
  · rintro ⟨a,s,name,ck,fire,win,z,_,_,_,match_,rfl⟩
    apply (CommForkHistories.reports_iff name fire).mpr
    have ran : run (initial t) [a.cut] = some s := by simp [run,fire]
    exact ⟨CommForkRecognition.check_iff.mp ck,win,(CommForkRecognition.key_of name) ▸ table_eq match_ ran⟩
  · intro h
    have obs := h
    obtain ⟨a,_,name,ck,_⟩ := obs
    obtain ⟨s,_,_,fire,_⟩ := CommForkReport.exposure (CommForkRecognition.check_iff.mp ck)
    obtain ⟨_,win,eq⟩ := (CommForkHistories.reports_iff name fire).mp h
    have ran : run (initial t) [a.cut] = some s := by simp [run,fire]
    obtain ⟨z,ss,ex,tr,matching⟩ := LampingProjection.realize_first ct fire
    exact ⟨a,s,name,ck,fire,win,z,ss,ex,tr,matching,eq.trans
      ((CommForkRecognition.key_of name) ▸ (table_eq matching ran).symm)⟩

private theorem original_fork (g : Net Tag) (obj divider : Addr) :
    GroupedLambdaSockets.front g (.input (.fork obj divider)) j = none := by
  unfold GroupedLambdaSockets.front
  cases hit : SocketCausality.resolve g (.fork obj divider) with
  | none => simp [FrozenSocketOrigins.locate,hit]
  | some pair =>
    obtain ⟨id,tag⟩ := pair
    rw [FrozenSocketOrigins.locate,hit]
    cases tag <;> first | rfl | (dsimp only [Bind.bind,Option.bind]; cases SubdividedSourcePorts.original g (.input (.fork obj divider)) <;> rfl)

/-- These input splitters and the two-lambda-front observer have disjoint
    domains at the key level, independently of the source script. -/
theorem disjoint (name : site k = some a) : GroupedLambdaSockets.fromKey g k = none := by
  rw [← CommForkRecognition.key_of name]
  unfold GroupedLambdaSockets.fromKey
  cases GroupedLambdaSockets.front g a.key.1 0 <;> simp [CommForkRecognition.Site.key,CommForkWalk.key,CommForkWalk.neg,original_fork]

def source := add (GroupedLambdaSockets.reports GroupedLambdaSockets.At) CommForkHistories.reports
def indexed := add (GroupedLambdaSockets.reports GroupedSocketLamping.Graph) graphs

theorem on_spine (name : site k = some a) : source t g k xs w ↔ CommForkHistories.reports t g k xs w := by
  constructor
  · rintro (⟨_,_,_,hit,_⟩|ok)
    · rw [disjoint name] at hit; cases hit
    · exact ok
  · exact Or.inr

theorem on_fronts (found : GroupedLambdaSockets.fromKey g k = some caps) :
    source t g k xs w ↔ GroupedLambdaSockets.reports GroupedLambdaSockets.At t g k xs w := by
  constructor
  · rintro (ok|⟨_,_,name,_⟩)
    · exact ok
    · rw [disjoint name] at found; cases found
  · exact Or.inl

/-- Switching both partial reports between source and Lamping formulations
    preserves the existing refinement, readback, scheduling and budget obligations. -/
theorem specification_iff (other : Reports) (o : Oracle) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let R := reader (add indexed other)
    let S := reader (add source other)
    (Represents R closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) ↔
    (Represents S closedInputs o ∧ MeetsSpec (SourceTableReference.paired S) o B I phys F obs) := by
  have eq {t : Term} (ct : t.Closed) : reader (add indexed other) t = reader (add source other) t := by
    funext r p n xs w
    simp only [reader,indexed,source,add,GroupedSocketLamping.reports_iff ct,graphs_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.CommForkSpecification
