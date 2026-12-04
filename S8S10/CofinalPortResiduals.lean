import S8S10.JoinedPortWindows
import S8S10.CheckpointAncestorComposition

namespace S8S10.PortOrigin.CofinalPortResiduals

open Lamping
open Lambda (ParallelHistory PermEq familySupport)
open Lambda.Labelled (LTerm)
open FiniteSourceHistory (run initial)
open Source (Addr binderAt)
open Development (Marked Mark)
open LampingPortContinuation (script Point)
open LampingPortContinuation renaming start → sourceLabel
open LampingProjection (encode)
open LampingReferenceFactor (GraphFor)
open CheckpointPortDescendants (ancestor edge)

/-- Ordinary source histories may stop between contractions of one family.
    The report's marks belong to its own cut throughout. -/
structure Cut (t : Term) where
  steps : List Addr
  term : Marked
  ran : run (initial t) steps = some term

noncomputable def Cut.history (c : Cut t) : ParallelHistory (sourceLabel t).erase (encode c.term.erase) :=
  (JoinedPortWindows.source_history c.ran).choose

theorem Cut.history_paths (c : Cut t) : c.history.derivation.paths = c.steps.map (List.map LampingProjection.direction) :=
  (JoinedPortWindows.source_history c.ran).choose_spec

/-- Identify a source cut inside the projected history modulo permutation.
    The suffix remains explicit so occurrences can be followed after the cut. -/
structure Replay (c : Cut t) (whole : ParallelHistory (sourceLabel t).erase dst) where
  tail : ParallelHistory (encode c.term.erase) dst
  agreement : PermEq (c.history.append tail) whole

/-- Any factorization of the same projected history gives exactly the same
    residual relation for both ends, including empty fibers. -/
theorem replay_independent (a : Replay c u) (b : Replay c w) (same : PermEq u w) :
    edge c.term (script a.tail) = edge c.term (script b.tail) :=
  CheckpointPortDescendants.permuted ((a.agreement.trans (same.trans b.agreement.symm)).cancel_prefix c.history)

/-- One graph extension handles all requested cuts. From it any actual graph
    continuation can be projected, and every cut still factors this projection.
    Only the number of graph betas in the chosen extension is bounded here. -/
theorem common (ct : t.Closed) (pre : AG.GraphTrace (LampingReferenceFactor.initial t) g ss)
    (cuts : List (Cut t)) :
    ∃ (h : GraphFor t) (ds : List AG.Schema), AG.GraphTrace g h ds ∧
      ds.countP LampingRelativePortReplay.betaEvent ≤ (cuts.flatMap (fun c => familySupport c.history)).length ∧
      ∀ {z ts}, AG.GraphTrace h z ts →
        ∃ (b : LTerm) (x : ParallelHistory (sourceLabel t).erase b.erase),
          AG.LabelledGraphProjection (LampingReferenceFactor.initial t) z (.inl ()) ((ss ++ ds) ++ ts)
            (sourceLabel t) b x ∧ ∀ c ∈ cuts, Nonempty (Replay c x) := by
  obtain ⟨a,raw,s,past,_,ran,enc,_⟩ := LampingProjection.project ct g pre
  have closed : Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨h,ds,b,y,next,small,cover⟩ := LampingRelativePortReplay.cofinal
    (Lambda.Labelled.init_is_INIT _) closed past (cuts.flatMap (fun c => familySupport c.history))
  obtain ⟨m,more,em⟩ := LampingProjection.replay_history (s := s) y.derivation.valid enc
  have pt : Point t h (ss ++ ds) b (raw.append y) m :=
    ⟨LampingPortContinuation.append past next,by rw [LampingPortContinuation.script_append,FiniteSourceHistory.run_append,ran]; exact more,em⟩
  refine ⟨h,ds,next.graph_trace,small,?_⟩
  intro z ts later
  obtain ⟨b',after,_,_,_,finish⟩ := pt.advance ct later
  refine ⟨b',_,finish.projected,?_⟩
  intro c mem
  obtain ⟨tail,ok⟩ := cover c.history (fun _ inside => List.mem_flatMap.mpr ⟨c,mem,inside⟩)
  exact ⟨⟨tail.append after,by simpa only [ParallelHistory.append_assoc] using ok.append after⟩⟩

/-- Leaves descended from the specified old variable. This only tests their
    constructor and ancestry, without querying their old or current binder. -/
def live (s : Marked) (xs : List Addr) (u : Term) (x : Mark) : Prop :=
  ∃ v i, Source.subtermAt u v = some (.var i) ∧ ancestor s xs v = some x

abbrev graphWire {t : Term} (g : GraphFor t) (v b : Addr) :=
  ∃ es, LampingBindingCursor.LexicalLoop g.net (.inl ()) v b es

/-- The graph at this cut continuation can answer a historical owner query
    precisely while at least one descendant variable survives. The old owner
    and the surviving variable are tested independently. -/
theorem surviving_iff (ct : t.Closed) (c : Cut t) (ran : run c.term xs = some u)
    {g : GraphFor t} (matching : AG.Matches g.net (.inl ()) (encode u.erase)) :
    (∃ v b, graphWire g v b ∧ ancestor c.term xs v = some x ∧ ancestor c.term xs b = some y) ↔
      live c.term xs u.erase x ∧ VariablePortReference.owner c.term x = some y := by
  constructor
  · rintro ⟨v,b,loop,atV,atB⟩
    have bound := (LampingBindingCursor.binding_iff matching).mpr loop
    obtain ⟨body,rest,rfl,obj,leaf⟩ := LexicalSubterm.binder_iff.mp bound
    exact ⟨⟨_,_,(LampingProjection.descend obj (.body :: rest)).trans leaf,atV⟩,
      CheckpointPortDescendants.old_binding c.ran ((CheckpointPortDescendants.edge_iff ran).mpr ⟨bound,atV,atB⟩)⟩
  · rintro ⟨⟨v,i,leaf,atV⟩,old⟩
    have cl := (FiniteSourceHistory.reach_of_run ran).erase.scoped
      ((FiniteSourceHistory.reach_of_run c.ran).erase.scoped ((FiniteSourceHistory.initial_erase t).symm ▸ ct))
    obtain ⟨b,bound⟩ := PortHistoryContinuation.closed_owner cl leaf
    have transported := (CheckpointPortDescendants.selected c.ran ran bound atV).mpr old
    exact ⟨v,b,(LampingBindingCursor.binding_iff matching).mp bound,(CheckpointPortDescendants.edge_iff ran).mp transported |>.2⟩

/-- Compute the entire list of residual address pairs for any query on the
    projected graph, including duplicates of the original wire and erasure. -/
theorem Replay.observations {c : Cut t} {b : LTerm} {whole : ParallelHistory (sourceLabel t).erase b.erase}
    {g : GraphFor t} (ct : t.Closed)
    (proj : AG.LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss (sourceLabel t) b whole)
    (r : Replay c whole) :
    ∃ u, run c.term (script r.tail) = some u ∧ encode u.erase = b.erase ∧
      ∀ x y, ∃ rows, CheckpointPortDescendants.entries c.term (script r.tail) x y = some rows ∧
        (∀ v a, (v,a) ∈ rows ↔ graphWire g v a ∧ ancestor c.term (script r.tail) v = some x ∧
          ancestor c.term (script r.tail) a = some y) ∧
        (rows ≠ [] ↔ live c.term (script r.tail) u.erase x ∧ VariablePortReference.owner c.term x = some y) := by
  obtain ⟨u,ran,enc⟩ := LampingProjection.replay_history (s := c.term) r.tail.derivation.valid rfl
  have closed : Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  have match_ : AG.Matches g.net (.inl ()) (encode u.erase) := enc.symm ▸ (LampingRelativePortReplay.domain closed proj).matching
  refine ⟨u,ran,enc,fun x y => ?_⟩
  obtain ⟨image,go,_⟩ := CheckpointPortDescendants.replay ran
  obtain ⟨rows,found⟩ : ∃ rows, CheckpointPortDescendants.entries c.term (script r.tail) x y = some rows := by
    simp [CheckpointPortDescendants.entries,go]
  have each (v a : Addr) := (CheckpointPortDescendants.entries_iff (v := v) (b := a) found).trans (CheckpointPortDescendants.edge_iff ran)
  simp only [LampingBindingCursor.binding_iff match_] at each
  refine ⟨rows,found,each,?_⟩
  rw [← surviving_iff ct c ran match_]
  constructor
  · intro ne
    obtain ⟨⟨v,a⟩,mem⟩ := List.exists_mem_of_ne_nil rows ne
    exact ⟨v,a,(each _ _).mp mem⟩
  · rintro ⟨v,a,hit⟩ empty
    have mem := (each _ _).mpr hit
    simp [empty] at mem

/-- Every later wire has an actual middle wire. Both ends factor through
    their respective middle occurrences, even if either has been copied. -/
theorem middle_wire (c : Cut t) (first : run c.term xs = some m) (second : run m ys = some u)
    (hit : edge c.term (xs ++ ys) x y v b) : ∃ p q, edge c.term xs x y p q := by
  have past : run (initial t) (c.steps ++ xs) = some m := by simp [FiniteSourceHistory.run_append,c.ran,first]
  have ran : run c.term (xs ++ ys) = some u := by simp [FiniteSourceHistory.run_append,first,second]
  obtain ⟨current,ax,ay⟩ := (CheckpointPortDescendants.edge_iff ran).mp hit
  obtain ⟨mx,my,middle⟩ := CheckpointPortDescendants.total second current
  obtain ⟨_,xAt,yAt⟩ := (CheckpointPortDescendants.edge_iff second).mp middle
  obtain ⟨p,q,atP,atQ,bound⟩ := (VariablePortReference.owner_iff past).mp
    (CheckpointPortDescendants.old_binding past middle)
  have back {l a : Addr} {old mid : Mark} (last : ancestor c.term (xs ++ ys) l = some old)
      (parent : ancestor m ys l = some mid) (pos : RepeatedSource.markAt m a = some mid) :
      ancestor c.term xs a = some old := by
    rw [← CheckpointCopyWords.at_position c.ran first,pos,Option.bind_some]
    simpa only [← CheckpointAncestorComposition.replay_through c.ran first second,parent,Option.bind_some] using last
  exact ⟨p,q,(CheckpointPortDescendants.edge_iff first).mpr ⟨bound,back ax xAt atP,back ay yAt atQ⟩⟩

/-- Loss is permanent under a further projected graph history. Alternate
    factorizations on the later side are allowed; their ordinary scripts
    need not contain the earlier script as a literal prefix. -/
theorem loss_persists {c : Cut t} {u : ParallelHistory (sourceLabel t).erase mid}
    {w : ParallelHistory (sourceLabel t).erase dst} (earlier : Replay c u) (later : Replay c w)
    (extension : ParallelHistory mid dst) (agrees : PermEq (u.append extension) w)
    (lost : ¬ ∃ v b, edge c.term (script earlier.tail) x y v b) :
    ¬ ∃ v b, edge c.term (script later.tail) x y v b := by
  let combined : Replay c (u.append extension) :=
    ⟨earlier.tail.append extension,by simpa only [ParallelHistory.append_assoc] using earlier.agreement.append extension⟩
  have same := replay_independent combined later agrees
  obtain ⟨s,first,enc⟩ := LampingProjection.replay_history (s := c.term) earlier.tail.derivation.valid rfl
  obtain ⟨z,second,_⟩ := LampingProjection.replay_history (s := s) extension.derivation.valid enc
  rintro ⟨v,b,wire⟩
  rw [← same] at wire
  change edge c.term (script (earlier.tail.append extension)) x y v b at wire
  rw [LampingPortContinuation.script_append] at wire
  exact lost (middle_wire c first second wire)

end S8S10.PortOrigin.CofinalPortResiduals
