import S8S10.LampingProjection

namespace S8S10.PortOrigin.LampingAdministrativeBindings

open Lamping
open LampingProjection (encode address AccessBinds)
open Lambda.Labelled (LTerm initLabels)
open Development (Marked)
open FiniteSourceHistory (initial run)

/-- A constraint on actual upstream rewrite schemas, inspected before
    projecting. It covers fan cancellation and unequal-index fan action. -/
def Administrative (schemas : List AG.Schema) := ∀ s ∈ schemas, ∀ i, s ≠ .beta i

/-- The upstream constructors already say that an auxiliary event leaves
    the *labelled* term unchanged. It also contributes zero source beta
    addresses, even if many actual graph interactions were needed. -/
theorem empty_script {B : Type} [Graph.FiniteNames B] {g h : AG.ActualNet B} {root : B}
    {s u : LTerm} {hist : Lambda.ParallelHistory s.erase u.erase}
    (p : AG.LabelledGraphProjection g h root schemas s u hist) (aux : Administrative schemas) :
    u = s ∧ hist.derivation.paths = [] := by
  induction p with
  | iso => exact ⟨rfl,rfl⟩
  | @cons g m h root r rs s x y first rest ev tail ih =>
    have hd := aux r List.mem_cons_self
    have tl : Administrative rs := fun k mem => aux k (List.mem_cons_of_mem _ mem)
    cases ev with
    | auxiliary => exact ih tl
    | beta => exact (hd _ rfl).elim

/-- One arbitrary finite prefix chooses a marked source history. Every
    administrative extension from the resulting graph retains all its
    lexical bindings and the entire labelled term. No target matching,
    source normal form, port equality, or prior pairing choice is assumed. -/
theorem stable_after_prefix {t : Term} (ct : t.Closed)
    {g : AG.ActualNet (AG.Boundary (initLabels (encode t)).erase)}
    (pre : AG.GraphTrace (AG.ActualNet.initial (initLabels (encode t)).erase) g schemas) :
    ∃ (label : LTerm) (history : Lambda.ParallelHistory (initLabels (encode t)).erase label.erase) (u : Marked),
      AG.LabelledGraphProjection (AG.ActualNet.initial (initLabels (encode t)).erase) g (.inl ()) schemas
        (initLabels (encode t)) label history ∧
      run (initial t) (history.derivation.paths.map address) = some u ∧ encode u.erase = label.erase ∧
      ∀ {h ss}, AG.GraphTrace g h ss → Administrative ss →
        (∃ hist : Lambda.ParallelHistory label.erase label.erase,
          AG.LabelledGraphProjection g h (.inl ()) ss label label hist ∧ hist.derivation.paths = []) ∧
        (∀ v b, AccessBinds h.net (.inl ()) v b ↔ Source.binderAt u.erase v = some b) ∧
        AccessBinds h.net (.inl ()) = AccessBinds g.net (.inl ()) := by
  let start := initLabels (encode t)
  have initEq : start.erase = encode t := Lambda.Labelled.erase_initLabels _
  have closed : Lambda.Closed start.erase := initEq.symm ▸ (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨label,hist,project,_,inputs,matches_⟩ := AG.initial_labelled_trace_projection start closed g schemas pre
  obtain ⟨u,replay,encoded⟩ := LampingProjection.replay_history (s := initial t) hist.derivation.valid
    (by rw [FiniteSourceHistory.initial_erase,initEq])
  have red : t.Reduces u.erase := by simpa [FiniteSourceHistory.initial_erase] using (FiniteSourceHistory.reach_of_run replay).erase
  have nowClosed : Lambda.Closed label.erase := encoded ▸ (LampingProjection.index_scoped u.erase 0).mpr (red.scoped ct)
  obtain ⟨flow⟩ := AG.encode_flowBalance start.erase 0
  obtain ⟨balance⟩ := AG.encode_indexed_balance start.erase 0
  obtain ⟨flow'⟩ := pre.flowBalance flow
  obtain ⟨balance'⟩ := pre.indexed_balance balance
  have transparent := AG.initial_trace_transparency start.erase closed g schemas pre
  refine ⟨label,hist,u,project,replay,encoded,fun tail aux => ?_⟩
  obtain ⟨last,lastHist,proj,_,_,atEnd⟩ := tail.labelled_projection flow' rfl balance' rfl inputs transparent matches_ nowClosed
  obtain ⟨rfl,empty⟩ := empty_script proj aux
  rw [← encoded] at atEnd matches_
  refine ⟨⟨lastHist,proj,empty⟩,fun _ _ => LampingProjection.accessBinds_iff _ _ atEnd,?_⟩
  funext v b
  exact propext ((LampingProjection.accessBinds_iff _ _ atEnd).trans (LampingProjection.accessBinds_iff _ _ matches_).symm)

end S8S10.PortOrigin.LampingAdministrativeBindings
