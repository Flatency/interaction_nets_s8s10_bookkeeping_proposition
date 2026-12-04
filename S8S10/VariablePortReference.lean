import S8S10.VariablePortReferenceCore
import S8S10.BodyReturnDomain

namespace S8S10.PortOrigin.VariablePortReference

open Source (Addr binderAt)
open Development (Mark Marked)
open RepeatedSource (markAt)
open SourceMarkWords (address? code)
open FiniteSourceHistory (initial run)
open FanJointWitness (Cells)

open LampingProjection (AccessBinds encode)

/-- At a genuine source substitution an internal binder follows its copy;
    a captured variable still resolves to the enclosing binder.  Read the
    owner mark in the successor at that independently determined address. -/
theorem owner_after_copy (before : FiniteSourceHistory.Reach (initial t) s)
    (fire : FiniteSourceHistory.step s cut = some u)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam lam body) arg))
    (use : Source.subtermAt body.erase v = some (.var (v.count .body)))
    (useMark : markAt body v = some x) (leafMark : markAt arg q = some y)
    (old : binderAt s.erase (cut ++ .arg :: q) = some a) :
    owner u (Lineage.inserted x y) = markAt u
      (match binderAt arg.erase q with | some b => cut ++ (v ++ b) | none => a) := by
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt, redex] at born
  have leaf : markAt u (cut ++ (v ++ q)) = some (Lineage.inserted x y) := by
    rw [DynamicBinderPorts.under (b := Development.inst body arg) born,
      Development.mark_after_inst body arg v q x use useMark,leafMark]
    rfl
  obtain ⟨xs,ran⟩ := before.exists_run
  have after_ := FiniteSourceHistory.reach_of_run (s := initial t) (t := u) (ps := xs ++ [cut])
    (by simp [FiniteSourceHistory.run_append,ran,run,fire])
  have free := SourceMarkWords.preserves after_ (SourceMarkWords.initial_free _)
  cases e : binderAt arg.erase q <;>
    simp [owner,SourceMarkWords.address_of_read free leaf,LexicalSubterm.argument_owner_after fire redex use old,e]

/-- All wires, including negative membership, on every matching graph.
    Asking the graph which binder a source variable reaches is independent
    of reaching the same binder from another variable. -/
theorem graph_iff {p : Ports} {t : Term} (ran : run (initial t) xs = some s)
    {g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t))}
    (matched : Lamping.AG.Matches g.net (.inl ()) (encode s.erase)) :
    (x,b) ∈ p.cell s i j ↔ p.contains i j x ∧
      ∃ v a, markAt s v = some x ∧ markAt s a = some b ∧ AccessBinds g.net (.inl ()) v a := by
  rw [mem_cell,owner_iff ran]
  exact and_congr_right fun _ => exists_congr fun v => exists_congr fun a =>
    and_congr_right fun _ => and_congr_right fun _ => (LampingProjection.accessBinds_iff _ _ matched).symm

/-- For a finite complete-family script obtain the graph witness from the
    upstream replay theorem. There is no source normal-form assumption. -/
theorem graph_replay {t : Term} (ct : t.Closed) (family : RepresentativePortReplay.FamilyScript t xs)
    (ran : run (initial t) xs = some s) (p : Ports) :
    ∃ (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t))),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode t)) g ∧
      ∀ i j x b, (x,b) ∈ p.cell s i j ↔ p.contains i j x ∧
        ∃ v a, markAt s v = some x ∧ markAt s a = some b ∧ AccessBinds g.net (.inl ()) v a := by
  obtain ⟨v,h,complete,paths⟩ := family
  obtain ⟨z,run_,erased⟩ := LampingProjection.replay_history h.derivation.valid
    (s := initial t) (by rw [FiniteSourceHistory.initial_erase])
  rw [paths,ran] at run_
  cases Option.some.inj run_
  obtain ⟨g,replay,_⟩ := LampingProducerPorts.replay ((LampingProjection.index_scoped t 0).mpr ct) complete
  obtain ⟨reach,match_⟩ := LampingMarkedWireCheck.replay_domain ((LampingProjection.index_scoped t 0).mpr ct) replay
  exact ⟨g,reach,fun _ _ _ _ => graph_iff ran (erased ▸ match_)⟩

end S8S10.PortOrigin.VariablePortReference
