import S8S10.StableTerminalObservations
import S8S10.CompleteFamilyScript
import S8S10.InterleavedObservations
import S8S10.NativeBindingProbe
import S8S10.LocalFanPatchReadCollision

namespace S8S10.PortOrigin.InterleavedStableTerminal

open Lamping
open Source (Addr)
open LampingProjection (encode)
open FiniteSourceHistory (initial run)
open StableTerminalObservations (graphRow guarded graphView probe initialGraph)
open LocalFanPatchReadCollision (term normal closed)
open InterleavedErasureCollision (leaf)

private def body : Addr := [.body,.body,.body]
private def rowsEarly : List (List Addr) :=
  [[body ++ [.arg,.body]], [body], [body ++ [.fn]]]
private def columnsEarly (first : Branch) : List (List Addr) :=
  [[body ++ [.arg]], [body ++ [.arg,first]], [body]]

private def early (s : Bool) := if s then columnsEarly .arg else rowsEarly
private def stableEarly (s : Bool) := if s then columnsEarly .fn else rowsEarly
private def finish (s : Bool) :=
  if s then columnsEarly .fn ++ [[body ++ [.fn,.arg], body ++ [.arg,.arg]]]
  else rowsEarly ++ [[body ++ [.arg]]]

private def residual (s : Bool) (rounds : List (List Addr)) :=
  (run (initial (term s)) rounds.flatten).map Development.Marked.erase
private def inputAt (s : Bool) (rounds : List (List Addr)) :=
  (residual s rounds).getD (.var 0)

private def checked (s : Bool) (rounds : List (List Addr)) :=
  CompleteFamilyScript.verify (encode (term s)) (encode (term s)) [] rounds &&
    (residual s rounds).isSome

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem replays (s : Bool) (ok : checked s rounds = true) :
    ∃ g schemas, AG.GraphTrace (initialGraph (term s)) g schemas ∧
      AG.Matches g.net (.inl ()) (encode (inputAt s rounds)) := by
  have valid := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨v,h,full,order⟩ := CompleteFamilyScript.sound valid
  obtain ⟨z,ran,erased⟩ := LampingProjection.replay_history h.derivation.valid
    (s := initial (term s)) (by rw [FiniteSourceHistory.initial_erase])
  rw [order] at ran
  have eq : inputAt s rounds = v := by
    simpa only [inputAt,residual,ran,Option.map_some,Option.getD_some] using
      LampingProjection.encode_injective erased
  rw [eq]
  unfold initialGraph
  rw [Lambda.Labelled.erase_initLabels]
  exact LampingProjection.realize_family ((LampingProjection.index_scoped _ _).mpr (closed s)) h full

private theorem plans (s : Bool) : checked s (early s) = true ∧ checked s (stableEarly s) = true ∧
    checked s (finish s) = true := by cases s <;> decide +kernel

/-- The same leaf is present before normalization on both sides. In the
    columns graph its application head is still reducible at this checkpoint. -/
theorem early_loops (s : Bool) :
    ∃ g schemas u, AG.GraphTrace (initialGraph (term s)) g schemas ∧
      AG.Matches g.net (.inl ()) (encode u) ∧ u.normal = false ∧
      (∀ b, (∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) leaf b edges) ↔
        b = (if s then [.body,.body] else [.body])) ∧
      (guarded leaf (graphView g (.inl ())) (.var (if s then 0 else 1)) ↔ s = false) := by
  obtain ⟨g,schemas,tr,m⟩ := replays s (plans s).1
  refine ⟨g,schemas,_,tr,m,by cases s <;> decide +kernel,fun b => ?_,?_⟩
  · rw [← LampingBindingCursor.binding_iff m]
    have owner : Source.binderAt (inputAt s (early s)) leaf =
        some (if s then [.body,.body] else [.body]) := by cases s <;> decide +kernel
    rw [owner,Option.some.injEq,eq_comm]
  · rw [StableTerminalObservations.guarded_matches m]
    cases s <;> decide +kernel

/-- For columns the first application in the right branch instead exposes
    a disagreement that is already stable while its sibling is reducible. -/
def stablePath (s : Bool) : Addr := if s then body ++ [.arg,.fn,.arg] else leaf

theorem early_stable (s : Bool) :
    ∃ g schemas u, AG.GraphTrace (initialGraph (term s)) g schemas ∧
      AG.Matches g.net (.inl ()) (encode u) ∧ u.normal = false ∧
      guarded (stablePath s) (graphView g (.inl ())) (.var 1) ∧
      (∀ b, (∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) (stablePath s) b edges) ↔ b = [.body]) ∧
      (stablePath s,.var 0) ∈ StableTerminalObservations.rows (normal (!s)) := by
  obtain ⟨g,schemas,tr,m⟩ := replays s (plans s).2.1
  refine ⟨g,schemas,_,tr,m,by cases s <;> decide +kernel,
    (StableTerminalObservations.guarded_matches m).mpr (by cases s <;> decide +kernel),fun b => ?_,
    by cases s <;> decide +kernel⟩
  rw [← LampingBindingCursor.binding_iff m]
  have owner : Source.binderAt (inputAt s (stableEarly s)) (stablePath s) = some [.body] := by
    cases s <;> decide +kernel
  rw [owner,Option.some.injEq,eq_comm]

/-- Select a complete-family prefix by output address. The disputed
    reading uses a graph whose matching term still has a beta. Remaining
    demands are checked on a replay computed on the input independently. -/
theorem output_rows (s : Bool) : ∀ r ∈ StableTerminalObservations.rows (normal s), graphRow (term s) r := by
  obtain ⟨g,schemas,u,tr,_,_,stable,_,_⟩ := early_stable s
  obtain ⟨h,hs,done_,match_⟩ := replays s (plans s).2.2
  have covers : (StableTerminalObservations.rows (normal s)).all
      (fun r => probe (inputAt s (finish s)) r.1 == some r.2) = true := by cases s <;> decide +kernel
  intro r mem
  by_cases atEarly : r = (stablePath s,.var 1)
  · subst r
    exact ⟨g,schemas,tr,stable⟩
  · exact ⟨h,hs,done_,(StableTerminalObservations.guarded_matches match_).mpr
      (beq_iff_eq.mp (List.all_eq_true.mp covers r mem))⟩

/-- This root-access observation is incompatible with the other term's
    normal form regardless of the proposed graph witness for each row. -/
theorem rejects_other (s : Bool) : ¬ graphRow (term s) (stablePath s,.var 0) := by
  obtain ⟨g,_,_,earlyTrace,_,_,first,_,_⟩ := early_stable s
  rintro ⟨h,_,trace,atH⟩
  obtain ⟨_,_,u,_,_,_,_,fromStart,atU,_⟩ := LampingProjection.project (closed s) h trace
  obtain ⟨_,_,a,_,_,_,_,earlyStart,atA,_⟩ := LampingProjection.project (closed s) g earlyTrace
  obtain ⟨v,uv,av⟩ := fromStart.confluent earlyStart
  have zero : probe v (stablePath s) = some (.var 0) :=
    StableTerminalObservations.probe_reduces uv ((StableTerminalObservations.guarded_matches atU).mp atH)
  have one : probe v (stablePath s) = some (.var 1) :=
    StableTerminalObservations.probe_reduces av ((StableTerminalObservations.guarded_matches atA).mp first)
  exact Option.noConfusion (zero.symm.trans one) (fun h => Nat.noConfusion (AG.AccessShape.var.inj h))

open GroupedRequestMachine (Node implementation machine erase init)
open InterleavedErasureCollision (rowsColored columnsColored rowsEnd columnsEnd)

def terminal (s : Bool) : Net Node := if s then columnsColored else rowsColored

private theorem keyed (s : Bool) {raw : Net Node} (rep : graphOf raw = graphOf (terminal s)) :
    LineageRootObservation.read (erase raw) (GroupedStackOrder.keyAt raw) 12
      (LampingTerminalPaths.rootCursor _) = some (normal s) := by
  have atRoot : GroupedKeyedObservation.atFuel (graphOf (terminal s)) 12 = some (normal s) := by
    cases s
    · exact GroupedKeyedObservation.rows_columns_at_twelve.1
    · exact GroupedKeyedObservation.rows_columns_at_twelve.2
  have eq := RootRequestAgreement.read_eq raw (GroupedStackOrder.keyAt raw) id Function.injective_id
    (fun n _ => by simp) 12 [] (fun _ => []) (fun _ => []) (.pin 0) (fun _ => rfl)
  exact eq.trans (GroupedKeyedObservation.raw_of_some (rep ▸ atRoot))

/-- Compare the actual keyed cursor at fuel twelve with a lexical loop
    from the original input while it is still reducible. The comparison
    covers every naming and node/wire enumeration of the colored terminal. -/
theorem terminal_leaf (s : Bool) :
    ∃ g schemas u, AG.GraphTrace (initialGraph (term s)) g schemas ∧
      AG.Matches g.net (.inl ()) (encode u) ∧ u.normal = false ∧
      ∀ raw : Net Node, graphOf raw = graphOf (terminal s) → ∀ b,
        (NativeBindingProbe.owner (erase raw) (GroupedStackOrder.keyAt raw) 12
          (LampingTerminalPaths.rootCursor _) leaf = some b ↔
            ∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) leaf b edges) ∧
          ((∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) leaf b edges) ↔
            b = (if s then [.body,.body] else [.body])) := by
  obtain ⟨g,schemas,u,tr,m,still,loop,_⟩ := early_loops s
  refine ⟨g,schemas,u,tr,m,still,fun raw rep b => ⟨?_,loop b⟩⟩
  rw [NativeBindingProbe.owner_of_read (keyed s rep) leaf,loop]
  have owner : Source.binderAt (normal s) leaf = some (if s then [.body,.body] else [.body]) := by
    cases s <;> decide +kernel
  rw [owner,Option.some.injEq,eq_comm]

/-- At either stopped S8S10 graph the actual retained-root observation
    agrees with the stable-graph specification on every proposed output. -/
theorem terminal_output (s : Bool) (w : Term) :
    RetainedRoot.physical (graphOf (terminal s)) w ↔
      ∀ r ∈ StableTerminalObservations.rows w, graphRow (term s) r := by
  have read : RetainedRoot.physical (graphOf (terminal s)) (normal s) := by
    cases s
    · exact RetainedRoot.collision_results.1
    · exact RetainedRoot.collision_results.2.1
  have exactRows := (StableTerminalObservations.normalForm_iff_graphRows (closed s) (normal s)).mpr (output_rows s)
  constructor
  · intro other
    exact RetainedRoot.physical_unique read other ▸ output_rows s
  · intro rows
    exact exactRows.unique ((StableTerminalObservations.normalForm_iff_graphRows (closed s) w).mpr rows) ▸ read

/-- Each maximal physical order has exactly these path tests, and any
    representative of its endpoint can be queried using `terminal_leaf`. -/
theorem all_orders (s : Bool) (maximal : Schedule.MaximalRun (RunStep implementation)
    (start implementation (fun _ => true) (term s) (closed s)) out) :
    ∃ h, out = some (19,h) ∧ h.val = graphOf (terminal s) ∧
      ∀ w, RetainedRoot.physical h.val w ↔
        ∀ r ∈ StableTerminalObservations.rows w, graphRow (term s) r := by
  have actual : ∃ fs, Schedule.Trace (Fire machine) fs (graphOf (init (fun _ => true) (term s)))
      (graphOf (terminal s)) ∧ fs.length = 19 ∧ Schedule.Terminal (PhysStep machine) (graphOf (terminal s)) := by
    cases s
    · exact InterleavedErasureCollision.colored_collision.1
    · exact InterleavedErasureCollision.colored_collision.2.1
  obtain ⟨_,tr,n,stop⟩ := actual
  obtain ⟨h,rep,live⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) tr
    (start implementation (fun _ => true) (term s) (closed s)) rfl
  have halt : Schedule.Terminal (RunStep implementation) h := by
    rintro u ⟨c,edge⟩
    exact stop u.val ⟨c,rep ▸ (edge : Fire machine h.val c u.val)⟩
  exact ⟨h,n ▸ PhysicalSquare.maximal live.steps halt maximal,rep,fun w => rep ▸ terminal_output s w⟩

end S8S10.PortOrigin.InterleavedStableTerminal
