import S8S10.LampingRelativePortReplay
import S8S10.PortHistoryContinuation

namespace S8S10.PortOrigin.JoinedPortWindows

open Lamping
open Lambda (ParallelHistory PermEq familySupport)
open Lambda.Labelled (LTerm)
open LampingRelativePortReplay (betaEvent)
open LampingPortContinuation (Point script)
open LampingPortContinuation renaming start → sourceLabel
open LampingReferenceFactor (GraphFor)
open LampingProjection (encode direction AccessBinds)
open FiniteSourceHistory (initial run)
open Development (Marked)
open PortHistory (Window History Table sourceRead)
open PortHistoryGraphWindows (Visits Reading)

/-- A legal ordinary prefix represented with exactly its own contraction
    addresses; the labelled initial term only fixes the upstream type. -/
theorem source_history (legal : run (initial t) xs = some m) :
    ∃ req : ParallelHistory (sourceLabel t).erase (encode m.erase), req.derivation.paths = xs.map (List.map direction) := by
  have e : encode (initial t).erase = (sourceLabel t).erase := by
    simp [sourceLabel,FiniteSourceHistory.initial_erase,Lambda.Labelled.erase_initLabels]
  let P := fun a => ∃ req : ParallelHistory a (encode m.erase), req.derivation.paths = xs.map (List.map direction)
  exact (congrArg P e).mp (LampingProjection.history_of_run legal)

/-- The old graph visits and the separately requested ordinary prefix can
    be extended to a common labelled interpretation. Earlier graph windows
    stay where they were observed. The two marked source endpoints are only
    asserted to share the same erasure. -/
structure Join {t : Term} {q : PortHistory.Plan} {g : GraphFor t} {v : Visits t q g}
    {a : LTerm} {raw : ParallelHistory (sourceLabel t).erase a.erase} {ps : List Source.Addr}
    {s : Marked} {h : History t q ps s} {tab : Table}
    (old : Reading v a raw h tab) (xs : List Source.Addr) (m : Marked) where
  target : GraphFor t
  schemas : List AG.Schema
  label : LTerm
  afterGraph : ParallelHistory a.erase label.erase
  projected : AG.LabelledGraphProjection g target (.inl ()) schemas a label afterGraph
  graphMark : Marked
  graphRun : run s (script afterGraph) = some graphMark
  graphTerm : encode graphMark.erase = label.erase
  requestedRun : run (initial t) xs = some m
  request : ParallelHistory (sourceLabel t).erase (encode m.erase)
  requested : request.derivation.paths = xs.map (List.map direction)
  afterSource : ParallelHistory (encode m.erase) label.erase
  agrees : PermEq (request.append afterSource) (raw.append afterGraph)
  sourceMark : Marked
  sourceRun : run m (script afterSource) = some sourceMark
  sourceTerm : sourceMark.erase = graphMark.erase
  betas : schemas.countP betaEvent ≤ (familySupport request).length

theorem exists_join (ct : t.Closed) (old : @Reading t q g v a raw ps s h tab) (legal : run (initial t) xs = some m) :
    Nonempty (Join old xs m) := by
  have closed : Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨req,which⟩ := source_history legal
  obtain ⟨z,ds,b,y,p,small,all_⟩ := LampingRelativePortReplay.cofinal (Lambda.Labelled.init_is_INIT _) closed old.point.2.projected (familySupport req)
  obtain ⟨ext,perm⟩ := all_ req (fun _ x => x)
  obtain ⟨gm,go,ge⟩ := LampingProjection.replay_history y.derivation.valid old.point.2.erased
  obtain ⟨sm,sgo,se⟩ := LampingProjection.replay_history (s := m) ext.derivation.valid rfl
  exact ⟨⟨z,ds,b,y,p,gm,go,ge,legal,req,which,ext,perm,sm,sgo,LampingProjection.encode_injective (se.trans ge.symm),small⟩⟩

theorem Join.window {old : @Reading t q g v a raw ps s h tab} (j : Join old xs m) (side : Bool) (w : Window) :
    Reading (.next v side w j.projected.graph_trace) j.label (raw.append j.afterGraph) (h.cross side w j.graphRun)
      (tab.extend (w.graph (AccessBinds j.target.net (.inl ())) t j.graphMark) s side) :=
  .next old side w _ j.projected j.graphRun j.graphTerm

/-- Both source replays end at the very label supplied by the graph
    projection. This includes binder ancestry, before erasing labels. -/
theorem Join.labels {old : @Reading t q g v a raw ps s h tab} (j : Join old xs m) :
    ∃ c : LTerm, Lambda.Labelled.History j.request.derivation.paths (sourceLabel t) c ∧ c.erase = encode m.erase ∧
      Lambda.Labelled.History j.afterSource.derivation.paths c j.label := by
  obtain ⟨c,pre,cut⟩ := Lambda.Labelled.lift_history j.request.derivation.valid (sourceLabel t) rfl
  obtain ⟨b,tail,_⟩ := Lambda.Labelled.lift_history j.afterSource.derivation.valid c cut
  have lbl : Lambda.Labelled.History (j.request.append j.afterSource).derivation.paths (sourceLabel t) b := by
    rw [ParallelHistory.derivation_append]
    exact pre.append tail
  have along := (LampingPortContinuation.append old.point.2.projected j.projected).label_history
  exact ⟨c,pre,cut,(Lambda.Labelled.PermEq.labelled_unique j.agrees rfl lbl along) ▸ tail⟩

/-- If a variable recorded in any independently chosen source window
    survives the join, its owner can be queried on the target graph itself.
    The old binder mark is derived through the suffix, never supplied as an
    endpoint match or as a bit from a candidate oracle. -/
theorem Join.variable {old : @Reading t q g v a raw ps s h tab} (j : Join old xs m)
    (ct : t.Closed) (asked : History t other xs m)
    (cell : (x,b) ∈ (asked.read (sourceRead t)).wires i side)
    (leaf : Source.subtermAt j.sourceMark.erase atVar = some (.var k))
    (origin : CheckpointPortDescendants.ancestor m (script j.afterSource) atVar = some x) :
    ∃ owner, (∃ edges, LampingBindingCursor.LexicalLoop j.target.net (.inl ()) atVar owner edges) ∧
      CheckpointPortDescendants.edge m (script j.afterSource) x b atVar owner ∧
      ∀ owner', (∃ edges, LampingBindingCursor.LexicalLoop j.target.net (.inl ()) atVar owner' edges) → owner' = owner := by
  obtain ⟨owner,_,_,bound,_,_,edge,_,_⟩ := PortHistoryContinuation.surviving_variable ct asked cell j.sourceRun leaf origin
  have point := (j.window false q.last).point.2
  have matching := (point.matches ct).2
  rw [← j.graphTerm,← j.sourceTerm] at matching
  exact ⟨owner,(LampingBindingCursor.binding_iff matching).mp bound,edge,fun _ loop =>
    Option.some.inj (((LampingBindingCursor.binding_iff matching).mpr loop).symm.trans bound)⟩

/-- An occupied cell after an additional visit is tested on residual
    variables of a saved wire, with both native row and column tickets.
    A surviving variable need not keep its earlier column. -/
def Join.support {old : @Reading t q g v a raw ps s h tab} (j : Join old xs m)
    (side : Bool) (w : Window) (i col : Bool) : Prop :=
  ∃ x b, (x,b) ∈ tab.wires i side ∧ ∃ leaf,
    CheckpointPortDescendants.ancestor s (script j.afterGraph) leaf = some x ∧
      PortHistoryContinuation.rowAt w t j.graphMark i leaf = true ∧ PortHistoryContinuation.Covers w t j.graphMark col leaf

theorem Join.select_iff {old : @Reading t q g v a raw ps s h tab} (j : Join old xs m)
    (ct : t.Closed) (side : Bool) (w : Window) (d : Bool) :
    BindingChoice.select (tab.extend (w.graph (AccessBinds j.target.net (.inl ())) t j.graphMark) s side).visible = some d ↔
      (∀ i col, PortHistoryMeaning.Exposed h i side ∧ PortHistoryMeaning.Available w t j.graphMark i col) ∧
      PreservesBinding (j.support side w) d := by
  rw [(j.window side w).choice ct]
  have slots (i col : Bool) :
      PortHistoryMeaning.Incidence (h.cross side w j.graphRun) i col ↔ j.support side w i col := by
    simpa only [support,old.exact ct] using (PortHistoryContinuation.occupied_iff
      (side := side) (i := i) (j := col) h j.graphRun w)
  change (_ ∧ ∀ i col, _ ↔ PortHistoryMeaning.Incidence (h.cross side w j.graphRun) i col) ↔ _
  simp only [slots]
  rfl

/-- A source-side sufficient condition at a decoded native meeting. The
    positive table is generated at the extended actual graph; for ANN the
    exclusion of contrary evidence still ranges over all ordinary scripts. -/
theorem Join.confirm {old : @Reading t q g v a raw ps s h tab} (j : Join old xs m)
    (ct : t.Closed) (side : Bool) (w : Window) (dec : D seed key = some (q.cross side w))
    (ready : ∀ i col, PortHistoryMeaning.Exposed h i side ∧ PortHistoryMeaning.Available w t j.graphMark i col)
    (fits : PreservesBinding (j.support side w) d)
    (excludes : d = true → ¬ PositiveReportSupport.OffDiagonal (PortHistorySelection.raw D) t seed key) :
    SourceReportSchedules.Selects (PositiveReportSupport.confirmed (ActualPortReports.raw D)) t seed key d := by
  have observed := j.window side w
  have chosen := (j.select_iff ct side w d).mpr ⟨ready,fits⟩
  have hit : SourceReportSchedules.Selects (ActualPortReports.raw D) t seed key d :=
    ⟨_,_,⟨_,dec,_,_,_,_,_,_,_,_,rfl,observed,.inl rfl⟩,chosen⟩
  cases d with
  | false => exact PositiveReportSupport.comm_iff.mpr hit
  | true => exact PositiveReportSupport.ann_iff.mpr ⟨hit,fun cross => excludes rfl (ActualPortReports.off_to_source ct cross)⟩

end S8S10.PortOrigin.JoinedPortWindows
