import S8S10.PortHistoryLamping
import Lamping.Lamping.LabelledProjectionSemantics
import Lamping.Lamping.ProjectedAuxExposure

namespace S8S10.PortOrigin.LampingPortContinuation

open Lamping
open AG (GraphTrace LabelledGraphProjection RootInputs Matches)
open Lambda (ParallelHistory)
open Lambda.Labelled (LTerm initLabels)
open LampingReferenceFactor (GraphFor)
open LampingProjection (encode address AccessBinds)
open Development (Marked)
open FiniteSourceHistory (initial run)
open PortHistory (History sourceRead checkpointRead)

abbrev start (t : Term) := initLabels (encode t)
abbrev script (h : ParallelHistory a b) := h.derivation.paths.map address

theorem script_append (x : ParallelHistory a b) (y : ParallelHistory b c) :
    script (x.append y) = script x ++ script y := by
  simp only [script,ParallelHistory.derivation_append,Lambda.Derivation.append,List.map_append]

/-- Concatenate the chosen labelled projections themselves. In particular
    the old-development order on either side of the boundary stays fixed. -/
theorem append {B : Type} [Graph.FiniteNames B] {g h z : AG.ActualNet B} {root : B}
    {a b c : LTerm} {x : ParallelHistory a.erase b.erase} {y : ParallelHistory b.erase c.erase}
    (p : LabelledGraphProjection g h root ss a b x) (q : LabelledGraphProjection h z root ds b c y) :
    LabelledGraphProjection g z root (ss ++ ds) a c (x.append y) := by
  induction q generalizing g a ss with
  | iso iso =>
    simpa using p.append_auxiliary (.iso iso) (by simp)
  | @cons h m z root tag ds b mid c first rest ev _ ih =>
    simpa only [List.append_assoc,List.singleton_append,ParallelHistory.append_assoc] using ih (p.snoc_event ev)

/-- A witness carries the actual labelled projection and its exact marked
    source execution. `advance` below extends this very witness. -/
structure Point (t : Term) (g : GraphFor t) (ss : List AG.Schema) (a : LTerm)
    (x : ParallelHistory (start t).erase a.erase) (s : Marked) : Prop where
  projected : LabelledGraphProjection (LampingReferenceFactor.initial t) g (.inl ()) ss (start t) a x
  marked : run (initial t) (script x) = some s
  erased : encode s.erase = a.erase

theorem origin (t : Term) : Point t (LampingReferenceFactor.initial t) [] (start t) (.nil _) (initial t) :=
  ⟨.iso (.refl _),rfl,by simp [start,FiniteSourceHistory.initial_erase,Lambda.Labelled.erase_initLabels]⟩

theorem Point.matches (p : Point t g ss a x s) (ct : t.Closed) :
    RootInputs g.net (.inl ()) ∧ Matches g.net (.inl ()) a.erase := by
  have closed : Lambda.Closed (start t).erase := by
    simpa only [start,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨flow⟩ := AG.encode_flowBalance (start t).erase 0
  obtain ⟨balance⟩ := AG.encode_indexed_balance (start t).erase 0
  exact p.projected.target_matches flow rfl balance rfl (AG.encode_closed_independence _ closed 0).rootInputs
    (AG.encode_closed_transparency _ closed 0) (AG.encode_closed_matches _ closed 0) closed

theorem Point.binds (p : Point t g ss a x s) (ct : t.Closed) :
    AccessBinds g.net (.inl ()) v b ↔ Source.binderAt s.erase v = some b :=
  LampingProjection.accessBinds_iff _ _ (p.erased.symm ▸ (p.matches ct).2)

/-- This also works across graph beta events. The source suffix starts at
    the caller's marked tree, rather than relabelling its erasure. -/
theorem Point.advance (p : Point t g ss a x s) (ct : t.Closed) (tail_ : GraphTrace g z ds) :
    ∃ (b : LTerm) (y : ParallelHistory a.erase b.erase) (u : Marked),
      LabelledGraphProjection g z (.inl ()) ds a b y ∧ run s (script y) = some u ∧
      Point t z (ss ++ ds) b (x.append y) u := by
  have closed : Lambda.Closed (start t).erase := by
    simpa only [start,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  have reduced : t.Reduces s.erase := by
    simpa [FiniteSourceHistory.initial_erase] using (FiniteSourceHistory.reach_of_run p.marked).erase
  have nowClosed : Lambda.Closed a.erase := p.erased ▸ (LampingProjection.index_scoped s.erase 0).mpr (reduced.scoped ct)
  obtain ⟨flow⟩ := AG.encode_flowBalance (start t).erase 0
  obtain ⟨balance⟩ := AG.encode_indexed_balance (start t).erase 0
  have tr := p.projected.graph_trace
  obtain ⟨flow'⟩ := tr.flowBalance flow
  obtain ⟨balance'⟩ := tr.indexed_balance balance
  have transparent := AG.initial_trace_transparency _ closed _ _ tr
  obtain ⟨inputs,match_⟩ := p.matches ct
  obtain ⟨b,y,aligned,_,_,_⟩ := tail_.labelled_projection flow' rfl balance' rfl inputs transparent match_ nowClosed
  obtain ⟨u,go,encoded⟩ := LampingProjection.replay_history y.derivation.valid p.erased
  exact ⟨b,y,u,aligned,go,append p.projected aligned,by rw [script_append,FiniteSourceHistory.run_append,p.marked]; exact go,encoded⟩

end S8S10.PortOrigin.LampingPortContinuation

