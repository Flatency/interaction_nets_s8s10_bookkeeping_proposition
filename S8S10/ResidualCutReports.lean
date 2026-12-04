import S8S10.ResidualInitialCut
import S8S10.CopiedWireProjection

namespace S8S10.PortOrigin.ResidualCutReports

open SourceReportSchedules (Reports Selects)
open FiniteSourceHistory (initial run)
open ResidualInitialCut (Exposure read)
open LampingSourceTableReader (markings)
open BindingChoice (select)
open Development (Marked)
open LampingProjection (AccessBinds encode)
open LampingCheckpointWires (after seed)

/-- First run an affine prefix, so each surviving input occurrence has a
    unique residual. Locate the same four native sockets there, then fire a
    common beta. Stamp the result with the actual history of this execution. -/
def reports : Reports := fun t g k xs w =>
  ∃ pre s, ∃ e : Exposure s, AffineOccurrenceTransport.affine t pre = true ∧
    run (initial t) pre = some s ∧ read g k s = some e ∧ xs = pre ++ [e.cut] ∧
    w = markings e.next e.rows

theorem choice (found : read g k s = some e) :
    select (markings e.next e.rows) = select e.rows :=
  LampingSourceTableReader.select_bound_rows _ _ (fun cell _ mem => ResidualInitialCut.lexical found cell mem)

theorem no_comm : ¬ Selects reports t g k false := by
  rintro ⟨_,_,⟨_,_,_,_,_,hit,_,rfl⟩,pick⟩
  exact ResidualInitialCut.no_comm hit ((choice hit).symm.trans pick)

/-- The transport and the binding test are separate. On any graph matching
    the actual successor, every candidate wire is explained and reflected by
    an upstream lexical loop, including negative membership judgments. -/
theorem graph_rows {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
    [Lamping.Graph.FiniteNames W] {G : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    {s : Marked} {e : Exposure s} (found : read g k s = some e)
    (matching : Lamping.AG.Matches G root (encode e.next.erase)) :
    (∃ ws, e.rows i j = some ws ∧ (v,b) ∈ ws) ↔ e.window.admits s.erase e.freshNext i j v b ∧
      ∃ edges, LampingBindingCursor.LexicalLoop G root v b edges :=
  LampingBinderCut.rows_iff e.window ((ResidualInitialCut.same_term found) ▸ matching)

/-- A finite upstream graph trace fixes one checkpoint for every ordinary
    source suffix. Its transported wires reconstruct the residual-cut table
    even when the suffix cannot be replayed as whole sharing families. -/
theorem projected (ct : t.Closed)
    (G : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (tr : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) G steps) :
    ∃ pre s, run (initial t) pre = some s ∧ ∀ qs a, run s qs = some a →
      ∀ g k (e : Exposure a), read g k a = some e → ∀ i j v b,
        (∃ ws, e.rows i j = some ws ∧ (v,b) ∈ ws) ↔ e.window.admits a.erase e.freshNext i j v b ∧
          CopiedWireProjection.WireAt e.next (after (seed s (AccessBinds G.net (.inl ()))) s (qs ++ [e.cut])) v b := by
  obtain ⟨_,hist,s,_,_,ran,_,_,_,edges⟩ := LampingProjection.project ct G tr
  refine ⟨_,s,ran,fun qs a tail_ g k e hit i j v b => ?_⟩
  have suffix_ : run s (qs ++ [e.cut]) = some e.next := by
    simp [FiniteSourceHistory.run_append,tail_,run,(ResidualInitialCut.read_spec hit).2.2.1]
  have end_ : run (initial t) (hist.derivation.paths.map LampingProjection.address ++ (qs ++ [e.cut])) = some e.next := by
    rw [FiniteSourceHistory.run_append,ran]; exact suffix_
  have actual : e.next.erase.Closed := (FiniteSourceHistory.reach_of_run end_).erase.scoped
    (by simpa [FiniteSourceHistory.initial_erase] using ct)
  have matched := Lamping.AG.encode_closed_matches (encode e.next.erase)
    ((LampingProjection.index_scoped _ 0).mpr actual) 0
  rw [graph_rows hit matched,← LampingBindingCursor.binding_iff matched,CopiedWireProjection.wireAt_iff end_]
  intro x y
  apply LampingCheckpointWires.after_iff ct ran suffix_
  intro x y
  simp only [seed,edges,VariablePortReference.owner_iff ran]

end S8S10.PortOrigin.ResidualCutReports
