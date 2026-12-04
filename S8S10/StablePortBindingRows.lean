import S8S10.CofinalTerminalObservations
import S8S10.CompletePortLamping

namespace S8S10.PortOrigin.StablePortBindingRows

open Lamping
open Source (Addr)
open Development (Marked Mark)
open FiniteSourceHistory (run initial)
open CompletePortLamping (PortMap ports graphReports)
open StableTerminalObservations (Row guarded graphView initialGraph probe)
open LampingReferenceFactor (GraphFor)

/-- A query selects marks and ports, including a possibly wrong binder.
    The only stability premise concerns the variable address at its source
    cut. Whether the cell contains the pair is left open. -/
structure Query (t : Term) (P : PortMap) where
  input : Net Tag
  pair : CompleteMeetingKeys.Key
  script : List Addr
  cut : Marked
  legal : run (initial t) script = some cut
  cells : FanJointWitness.Cells
  reported : graphReports P t input pair script cells
  row : Bool
  col : Bool
  useAt : Addr
  ownerAt : Addr
  useMark : Mark
  ownerMark : Mark
  useFound : RepeatedSource.markAt cut useAt = some useMark
  ownerFound : RepeatedSource.markAt cut ownerAt = some ownerMark
  index : Nat
  stable : probe cut.erase useAt = some (.var index)

def Query.contains (q : Query t P) : Prop :=
  ∃ ws, q.cells q.row q.col = some ws ∧ (q.useMark,q.ownerMark) ∈ ws

def Query.admitted (q : Query t P) : Prop :=
  ∃ l r, (ports P t q.input q.pair q.script q.cut).positive q.row = some l ∧
    (ports P t q.input q.pair q.script q.cut).negative q.col = some r ∧
    l q.useAt q.ownerAt = true ∧ r q.useAt q.ownerAt = true

private abbrev demand (q : Query t P) : Row := (q.useAt,.var q.index)

private theorem cell (ct : t.Closed) (q : Query t P) :
    q.contains ↔ q.admitted ∧ Source.binderAt q.cut.erase q.useAt = some q.ownerAt := by
  rw [Query.contains,CompletePortLamping.report_cell ct q.reported q.legal q.useFound q.ownerFound]
  exact ⟨fun ⟨l,r,hl,hr,u,v,edge⟩ => ⟨⟨l,r,hl,hr,u,v⟩,edge⟩,
    fun ⟨⟨l,r,hl,hr,u,v⟩,edge⟩ => ⟨l,r,hl,hr,u,v,edge⟩⟩

/-- A finite batch may mix contacts, histories, port slots and candidate
    owners. All stable cell memberships can be tested on one continuation
    of any given Lamping prefix and on every further extension of it. -/
theorem common_graph (ct : t.Closed) (pre : AG.GraphTrace (initialGraph t) g ss)
    (qs : List (Query t P)) :
    ∃ (h : GraphFor t) (ds : List AG.Schema), AG.GraphTrace g h ds ∧
      ∀ {z ts}, AG.GraphTrace h z ts → ∀ q ∈ qs, q.contains ↔ q.admitted ∧
        ∃ edges, LampingBindingCursor.LexicalLoop z.net (.inl ()) q.useAt q.ownerAt edges := by
  have evidence : ∀ r ∈ qs.map demand, CofinalTerminalObservations.SourceRow t r := by
    intro r mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨q.cut.erase,by simpa only [FiniteSourceHistory.initial_erase] using
      (FiniteSourceHistory.reach_of_run q.legal).erase,q.stable⟩
  obtain ⟨h,ds,go,seen⟩ := CofinalTerminalObservations.realize ct pre _ evidence
  refine ⟨h,ds,go,?_⟩
  intro z ts later q mem
  have stable := seen (demand q) (List.mem_map_of_mem mem)
  have loop_iff := CofinalTerminalObservations.lexical_loop_after (owner := q.ownerAt) ct (pre.trans go) stable later
  exact (cell ct q).trans (and_congr_right fun _ =>
    (LampingProjection.variable_owner (CofinalTerminalObservations.var_at _ _ q.stable)).trans loop_iff.symm)

end S8S10.PortOrigin.StablePortBindingRows

