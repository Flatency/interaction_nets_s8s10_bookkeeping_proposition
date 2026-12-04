import S8S10.LampingTerminalPaths
import S8S10.LocalFanPatchReadCollision
import S8S10.FanStackDepth
import S8S10.LampingNormalEndpoint

namespace S8S10.PortOrigin.InterleavedLampingPaths

open Lamping
open LocalFanPatch (Node implementation eraseNode)
open LocalFanPatchReadCollision (term normal closed eager residentBit bitPolicy bitRead)
open InterleavedErasureCollision (leaf)
open LampingProjection (encode AccessBinds)
open LampingTerminalPaths (rootCursor Covers Binds)

def owner (columns : Bool) : Source.Addr := if columns then [.body,.body] else [.body]

private theorem source_nf (s : Bool) : (term s).NormalFormOf (normal s) := by
  cases s
  · exact InterleavedErasureCollision.sources.2.2.1
  · exact InterleavedErasureCollision.sources.2.2.2

private theorem leaf_owner (s : Bool) : Source.binderAt (normal s) leaf = some (owner s) := by
  cases s
  · exact InterleavedErasureCollision.different_binders.2.2.1
  · exact InterleavedErasureCollision.different_binders.2.2.2

/-- Compute just the disputed leaf directly on the recorded terminals.
    Ten cursor visits suffice for both inputs; nine expose no variable. -/
theorem leaf_query (s : Bool) :
    let raw := LocalFanPatch.decode bitPolicy (LocalFanPatchReadCollision.last s)
    let atDepth := fun k => KeyedRootPaths.probe (raw.mapLabels eraseNode) (residentBit raw) k
      (rootCursor Bool) (leaf.map LampingProjection.direction)
    atDepth 9 = none ∧ atDepth 10 = some (.var (if s then 0 else 1)) := by
  cases s <;> decide +kernel

/-- A single reachable Lamping graph per input works for all native orders
    and all physical node namings. Both the bit cursor and Lamping's access
    paths distinguish the binder at the common leaf from every other binder. -/
theorem all_orders (s : Bool) :
    ∃ g schemas, AG.GraphTrace (AG.ActualNet.initial (Lambda.Labelled.initLabels (encode (term s))).erase) g schemas ∧
      AG.Matches g.net (.inl ()) (encode (normal s)) ∧
      ∀ out, Schedule.MaximalRun (RunStep (implementation bitPolicy))
        (start _ eager (term s) (closed s)) out → ∃ h, out = some (19,h) ∧
        ∀ raw : Net (Node Bool), graphOf raw = h.val →
          Covers (raw.mapLabels eraseNode) (residentBit raw) (rootCursor Bool) g (.inl ()) ∧
          ∀ b, (Binds (raw.mapLabels eraseNode) (residentBit raw) (rootCursor Bool) leaf b ↔
            AccessBinds g.net (.inl ()) leaf b) ∧ (AccessBinds g.net (.inl ()) leaf b ↔ b = owner s) := by
  have nf := source_nf s
  obtain ⟨g,schemas,trace,matching⟩ := LampingTerminalPaths.matching_result (closed s) nf
  refine ⟨g,schemas,trace,matching,?_⟩
  intro out run
  obtain ⟨h,done_,reads,_⟩ := LocalFanPatchReadCollision.bit_read_all_orders s run
  refine ⟨h,done_,?_⟩
  intro raw rep
  have seen : bitRead (graphOf raw) (normal s) := rep ▸ (reads _).mpr nf
  have cover := (LampingTerminalPaths.covers_iff_read matching).mpr
    (LocalFanPatchReadCollision.bit_cursor seen)
  refine ⟨cover,fun b => ⟨LampingTerminalPaths.binds_iff matching cover,?_⟩⟩
  rw [LampingProjection.accessBinds_iff _ _ matching,leaf_owner,Option.some.injEq]
  exact eq_comm

/-- Both sources have a reachable AG endpoint. Whichever endpoint is chosen,
    its physical binding loop at the disputed leaf names the same abstraction
    as the bit reader on every maximal native schedule. -/
theorem all_endpoint_binders (s : Bool) :
    (∃ g, LampingNormalEndpoint.Endpoint (term s) g) ∧
    ∀ g, LampingNormalEndpoint.Endpoint (term s) g → ∀ out,
      Schedule.MaximalRun (RunStep (implementation bitPolicy)) (start _ eager (term s) (closed s)) out →
      ∃ h, out = some (19,h) ∧ ∀ raw : Net (Node Bool), graphOf raw = h.val → ∀ b,
        (Binds (raw.mapLabels eraseNode) (residentBit raw) (rootCursor Bool) leaf b ↔
          ∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) leaf b edges) ∧
        ((∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) leaf b edges) ↔ b = owner s) := by
  obtain ⟨_, _, _, _, schedules⟩ := all_orders s
  have nf := source_nf s
  refine ⟨(LampingNormalEndpoint.exists_iff (closed s)).mpr ⟨_, nf⟩, ?_⟩
  intro g endpoint out run
  have matching := (endpoint.matches_iff (closed s)).mpr nf
  obtain ⟨h, fin, reads⟩ := schedules out run
  refine ⟨h, fin, ?_⟩
  intro raw naming b
  have loop : (∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) leaf b edges) ↔ b = owner s := by
    rw [← LampingBindingCursor.binding_iff matching, leaf_owner, Option.some.injEq, eq_comm]
  have old := (reads raw naming).2 b
  exact ⟨(old.1.trans old.2).trans loop.symm, loop⟩

/-- On the duplicated Church-four terminal every assignment of keys misses
    an actual root observation of *each* reachable Lamping graph. The
    missing path may depend on the assignment and on the graph. -/
theorem duplicated_four_misses {K : Type} [DecidableEq K] (keys : Nat → Option K)
    (trace : AG.GraphTrace (AG.ActualNet.initial
      (Lambda.Labelled.initLabels (encode FrontCopySoundnessTest.source)).erase) g schemas) :
    ∃ (access : AG.RootAccess g.net (.inl ())) (shape : AG.AccessShape), AG.Observes g.net access.val shape ∧
      ∀ k, KeyedRootPaths.probe (GroupedRequestMachine.erase FrontCopySoundnessTest.terminalNet) keys k
        (rootCursor K) (AG.accessWord g.net access.val) ≠ some shape := by
  obtain ⟨_,_,_,_,_,_,_,_,matching,_⟩ := LampingProjection.project FrontCopySoundnessTest.closed g trace
  apply Classical.byContradiction
  intro noMiss
  have cover : Covers (GroupedRequestMachine.erase FrontCopySoundnessTest.terminalNet) keys (rootCursor K) g (.inl ()) := by
    intro access shape seen
    exact Classical.byContradiction fun failed =>
      noMiss ⟨access,shape,seen,fun k ok => failed ⟨k,ok⟩⟩
  obtain ⟨k,whole⟩ := (LampingTerminalPaths.covers_iff_read matching).mp cover
  exact Option.noConfusion ((FanStackDepth.duplicated_four keys k).symm.trans whole)

end S8S10.PortOrigin.InterleavedLampingPaths
