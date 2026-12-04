import S8S10.PartialBindingPaths
import S8S10.ResidualRequestReadback

namespace S8S10.PortOrigin.PartialBindingSchedules

open PartialBindingPaths (Tree snapshot)
open LineageRootObservation (Cursor Visit visit)
open GroupedRequestMachine (Node erase)
open GroupedStackOrder (keyAt Key)
open Readback (mate label view)
open LampingTerminalPaths (rootCursor)

private def renameCursor (f : Nat → Nat) (c : Cursor K) : Cursor K :=
  ⟨c.env.map f,c.branches,renameEndpoint f c.sink⟩

private def renameVisit (f : Nat → Nat) : Visit K → Visit K
  | .var i => .var i
  | .lam b => .lam (renameCursor f b)
  | .app l r => .app (renameCursor f l) (renameCursor f r)
  | .hop u => .hop (renameCursor f u)

private theorem visit_map [DecidableEq K] {x y : Nat → Option K} {f : Nat → Nat}
    (inj : Function.Injective f) (wire : ∀ p, mate h (renameEndpoint f p) = (mate g p).map (renameEndpoint f))
    (tags : ∀ n, label h (f n) = label g n) (keys : ∀ n, y (f n) = x n) (c : Cursor K) :
    visit h y (renameCursor f c) = (visit g x c).map (renameVisit f) := by
  obtain ⟨env,st,e⟩ := c
  simp only [visit,renameCursor,Readback.view_transport wire tags]
  cases v : view g e with
  | binder n =>
    have eq := congrArg (Option.map (Visit.var (K := K))) (Readback.idx_rename (fun eq => inj eq) env n)
    simpa only [Readback.View.rename,List.idxOf?_eq_map_finIdxOf?_val,Option.map_map,Function.comp_def,renameVisit] using eq
  | abstraction n => rfl
  | application l r => rfl
  | follow p =>
    cases p with
    | pin => rfl
    | port n j => cases j with
      | succ => rfl
      | zero =>
        simp only [Readback.View.rename,show renameEndpoint f (.port n 0) = .port (f n) 0 from rfl,keys,wire]
        cases x n with
        | none => rfl
        | some key => cases mate g e with
          | none => rfl
          | some p => cases p <;> rfl
  | stuck =>
    simp only [Readback.View.rename,wire]
    cases mate g e with
    | none => rfl
    | some p => cases p with
      | pin => rfl
      | port n j => cases j with
        | succ => rfl
        | zero =>
          simp only [Option.map_some,renameEndpoint,tags,keys]
          cases (label g n == some .dupPos) <;> cases x n <;> simp [guard,failure]
          split <;> rfl

private theorem transport [DecidableEq K] {x y : Nat → Option K} {f : Nat → Nat}
    (inj : Function.Injective f) (wire : ∀ p, mate h (renameEndpoint f p) = (mate g p).map (renameEndpoint f))
    (tags : ∀ n, label h (f n) = label g n) (keys : ∀ n, y (f n) = x n) (k : Nat) (c : Cursor K) :
    snapshot h y k (renameCursor f c) = snapshot g x k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [snapshot,visit_map inj wire tags keys]
    cases visit g x c with
    | none => rfl
    | some v => cases v <;> simp only [Option.map_some,renameVisit,ih]

private theorem probe_transport [DecidableEq K] {x y : Nat → Option K} {f : Nat → Nat}
    (inj : Function.Injective f) (wire : ∀ p, mate h (renameEndpoint f p) = (mate g p).map (renameEndpoint f))
    (tags : ∀ n, label h (f n) = label g n) (keys : ∀ n, y (f n) = x n) (k : Nat) (c : Cursor K) (p : Lamping.Lambda.Path) :
    KeyedRootPaths.probe h y k (renameCursor f c) p = KeyedRootPaths.probe g x k c p := by
  induction k generalizing c p with
  | zero => rfl
  | succ k ih =>
    simp only [KeyedRootPaths.probe,visit_map inj wire tags keys]
    cases visit g x c with
    | none => cases p <;> rfl
    | some v =>
      cases v <;> cases p with
      | nil => simp only [Option.map_some,renameVisit,ih]
      | cons d p => cases d <;> simp only [Option.map_some,renameVisit,ih]

/-- A change of presentation preserves exactly the three queries used
    by the cursor: mates, syntax tags, and retained fan records. -/
private theorem presentation_queries (p : Presentation g h) (nd : (g.nodes.map Prod.fst).Nodup) :
    ∃ f : Nat → Nat, Function.Injective f ∧
      (∀ e, mate (erase h) (renameEndpoint f e) = (mate (erase g) e).map (renameEndpoint f)) ∧
      (∀ n, label (erase h) (f n) = label (erase g) n) ∧ ∀ n, keyAt h (f n) = keyAt g n := by
  have ident : renameEndpoint id = id := by funext e; cases e <;> rfl
  cases p with
  | rename f inv l _ =>
    have inj : Function.Injective f := fun _ _ eq => by simpa only [l] using congrArg inv eq
    refine ⟨f,inj,?_,?_,?_⟩
    · intro e; rw [GroupedKeyedObservation.erase_rename]; exact Readback.mate_rename _ (fun h => inj h) _
    · intro n; rw [GroupedKeyedObservation.erase_rename]; exact Readback.label_rename _ (fun h => inj h) _
    · intro n; simp [keyAt,Net.renameNodes,GroupedKeyedObservation.lookup_rename inj]
  | order ns ws =>
    refine ⟨id,Function.injective_id,?_,?_,?_⟩
    · intro e; simpa only [ident,id_eq,Option.map_id] using Readback.unique_perm (ws.symm.filterMap _)
    · intro n; exact Readback.unique_perm ((ns.map (fun row => (row.1,GroupedRequestMachine.eraseTag row.2))).symm.filterMap _)
    · intro n
      have tags : h.nodes.lookup n = g.nodes.lookup n := by
        apply Option.ext
        intro node
        rw [GroupedKeyedObservation.lookup_spec ((ns.map Prod.fst).nodup_iff.mp nd),GroupedKeyedObservation.lookup_spec nd]
        exact ns.symm.mem_iff
      simp [keyAt,tags]
  | flip x y rest eq =>
    refine ⟨id,Function.injective_id,?_,fun _ => rfl,fun _ => rfl⟩
    intro e
    by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [mate,erase,Net.mapLabels]

private def onGraph (q : Net Node → Option α)
    (respects : ∀ {g h}, Presentation g h → (g.nodes.map Prod.fst).Nodup → q g = q h) (g : Graph Node) : Option α :=
  Quot.lift (fun r => if (r.nodes.map Prod.fst).Nodup then q r else none) (by
    intro r s p
    have ids := congrArg ReachableNodeIds.graphUnique (Quot.sound p)
    change (r.nodes.map Prod.fst).Nodup = (s.nodes.map Prod.fst).Nodup at ids
    by_cases nd : (r.nodes.map Prod.fst).Nodup <;> simp [← ids,nd]
    exact respects p nd) g

/-- A finite partial observation of the actual graph with its records. -/
def physical (g : Graph Node) (k : Nat) : Option Tree :=
  onGraph (fun raw => snapshot (erase raw) (keyAt raw) k (rootCursor _)) (by
    intro r s p nd
    obtain ⟨f,inj,wire,tags,keys⟩ := presentation_queries p nd
    exact (transport inj wire tags keys k (rootCursor _)).symm) g

theorem representative (nd : (g.nodes.map Prod.fst).Nodup) :
    physical (graphOf g) k = snapshot (erase g) (keyAt g) k (rootCursor _) := if_pos nd

/-- Probe just one path, regardless of whether the other branches can
    be surveyed in finite time. -/
def physicalShape (g : Graph Node) (k : Nat) (p : Lamping.Lambda.Path) : Option Lamping.AG.AccessShape :=
  onGraph (fun raw => KeyedRootPaths.probe (erase raw) (keyAt raw) k (rootCursor _) p) (by
    intro r s rel nd
    obtain ⟨f,inj,wire,tags,keys⟩ := presentation_queries rel nd
    exact (probe_transport inj wire tags keys k (rootCursor _) p).symm) g

theorem shape_representative (nd : (g.nodes.map Prod.fst).Nodup) :
    physicalShape (graphOf g) k p = KeyedRootPaths.probe (erase g) (keyAt g) k (rootCursor _) p := if_pos nd

theorem history (ct : t.Closed)
    (pre : Schedule.Trace GroupedReferenceProjection.Framed fs (GroupedRequestMachine.init A t) raw) (k : Nat) :
    snapshot (erase raw) (ResidualRequestAlignment.keyAt ⟨erase raw,fs.reverse⟩) k (rootCursor _) =
      physical (graphOf raw) k :=
  (PartialBindingPaths.physical_prefix ct pre k _).trans (representative (SoleFanTraceProjection.nodeIds pre)).symm

theorem history_shape (ct : t.Closed)
    (pre : Schedule.Trace GroupedReferenceProjection.Framed fs (GroupedRequestMachine.init A t) raw) (k : Nat) (p : Lamping.Lambda.Path) :
    KeyedRootPaths.probe (erase raw) (ResidualRequestAlignment.keyAt ⟨erase raw,fs.reverse⟩) k (rootCursor _) p =
      physicalShape (graphOf raw) k p :=
  (PartialBindingPaths.physical_probe ct pre k _ p).trans (shape_representative (SoleFanTraceProjection.nodeIds pre)).symm

/-- Different schedules and allocations reaching the same graph with records
    yield the same partial lexical observation without equating their keys. -/
theorem across (ct : t.Closed)
    (left : Schedule.Trace GroupedReferenceProjection.Framed fs (GroupedRequestMachine.init A t) g)
    (right : Schedule.Trace GroupedReferenceProjection.Framed hs (GroupedRequestMachine.init A t) h)
    (same : graphOf g = graphOf h) (k : Nat) :
    snapshot (erase g) (ResidualRequestAlignment.keyAt ⟨erase g,fs.reverse⟩) k (rootCursor _) =
      snapshot (erase h) (ResidualRequestAlignment.keyAt ⟨erase h,hs.reverse⟩) k (rootCursor _) := by
  rw [history ct left,history ct right,same]

/-- Any actual finite prefix has a reference replay giving this physical
    observation at every depth, including prefixes ending on active pairs. -/
theorem from_quotient (ct : t.Closed)
    (pre : Schedule.Trace (Fire GroupedRequestMachine.machine) cs (graphOf (GroupedRequestMachine.init A t)) target) :
    ∃ raw fs, graphOf raw = target ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      GroupedRefinement.CoupledPrefix ResidualRequestAlignment.compareRequests A t fs raw ∧
      ∀ k, snapshot (erase raw) (ResidualRequestAlignment.keyAt ⟨erase raw,fs.reverse⟩) k (rootCursor _) = physical target k := by
  obtain ⟨raw,fs,rfl,cost,path,_,_⟩ := ResidualRequestReadback.from_quotient ct pre
  exact ⟨raw,fs,rfl,cost,path,history ct path.physical⟩

open Lamping
open LampingProjection (encode direction)

/-- Check one physical address against any access of the report's common
    reachable Lamping graph. This applies to live contacts in the middle of
    an execution without requiring the rest of the physical graph to read. -/
theorem contact (ct : t.Closed)
    (pre : Schedule.Trace GroupedReferenceProjection.Framed fs (GroupedRequestMachine.init A t) raw)
    (observed : LampingContactReadings.Observed t ⟨erase raw,fs.reverse⟩ pos neg cells) :
    let r := RefState.mk (erase raw) fs.reverse
    ∃ name, ∃ ports : LampingContactReadings.Ports, ∃ target : AG.ActualNet (AG.Boundary (encode t)),
      ProducerBindingTransport.key r pos neg = some name ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) target ∧
      (∀ i j, (cells i j).isSome = ports.ready r.initialNet name i j) ∧
      ∀ (access : AG.RootAccess target.net (.inl ())) v shape k,
        AG.accessWord target.net access.val = v.map direction → AG.Observes target.net access.val shape →
        physicalShape (graphOf raw) k (v.map direction) = some shape → ∀ i j b,
        ((∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
          NativeBindingProbe.owner (erase raw) (ResidualRequestAlignment.keyAt r) k (rootCursor _) v = some b ∧
          ports.admits r.initialNet name i j v b) := by
  dsimp only
  obtain ⟨name,ports,_,_,target,named,_,_,reached,matching,mask,rows,_⟩ := PartialBindingPaths.report ct observed
  refine ⟨name,ports,target,named,reached,mask,?_⟩
  intro access v shape k word seen actual i j b
  rw [rows,PartialBindingPaths.owner_of_access matching access word seen ((history_shape ct pre k _).trans actual)]

end S8S10.PortOrigin.PartialBindingSchedules
