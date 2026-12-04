import S8S10.OmegaSocketBindings
import S8S10.SocketCausality

namespace S8S10.PortOrigin.OmegaSocketCoverage

open ReferenceExamples (omega)
open SocketCausality (Tree atNode table)
open OmegaSocketBindings (Site before afterBeta frontier)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)

private def spread (slot : Nat) : Tree :=
  .output (actionOf .lam .dupNeg false) slot (.input (.lambda [.arg]))
    (.input (.fork [.fn] [.fn,.body,.arg]))

private def comm (slot : Nat) : Tree :=
  .output (actionOf .dupPos .dupNeg false) slot (spread 2) (.input (.fork [.arg] [.arg,.body,.arg]))

private def app (slot : Nat) : Tree :=
  .output (actionOf .dupPos .app false) slot (comm 2) (.input (.application [.arg,.body]))

private def frozen (slot : Nat) : Tree :=
  .output (actionOf .lapp .dupNeg false) slot (.input (.application [.arg,.body])) (spread 3)

inductive Contact where
  | bodyReturn | argument | frozenFunction | frozenArgument
  deriving DecidableEq, Repr

instance : Coe Site Contact := ⟨fun s => match s with
  | .bodyReturn => .bodyReturn | .argument => .argument⟩

def Contact.expected : Contact → Bool → PropagatedSocket.Socket
  | .bodyReturn => Site.bodyReturn.expected
  | .argument | .frozenArgument => Site.argument.expected
  | .frozenFunction => fun b => ⟨[[.arg,.body,.fn]],[[.fn,.body,if b then .arg else .fn]]⟩

def Contact.bindings : Contact → Bool → List PropagatedSocket.Wire
  | .bodyReturn => Site.bodyReturn.bindings
  | .argument | .frozenArgument => Site.argument.bindings
  | .frozenFunction => fun b =>
    let branch : Branch := if b then .arg else .fn
    [([branch,.body,.fn],[branch])]

private theorem source_wires (s : Contact) (b : Bool) :
    PropagatedSocket.wires before afterBeta (s.expected b) = s.bindings b := by
  cases s with
  | bodyReturn => exact OmegaSocketBindings.source_wires .bodyReturn b
  | argument | frozenArgument => exact OmegaSocketBindings.source_wires .argument b
  | frozenFunction => cases b <;> decide

/-- Only original source locations, past interaction kinds and local RHS
    slots identify the site. Neither the four bindings nor a global node
    identifier participates in this comparison. -/
def producers : Contact → Tree × Tree
  | .bodyReturn => (app 3,spread 3)
  | .argument => (comm 3,app 2)
  | .frozenFunction => (comm 2,frozen 3)
  | .frozenArgument => (comm 3,frozen 2)

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option Contact := do
  guard (r.source? == some omega && decide (HistoryOracle.LiveFan r p n))
  let pos ← atNode r p .dupPos
  let neg ← atNode r n .dupNeg
  [Contact.bodyReturn,.argument,.frozenFunction,.frozenArgument].find? fun s => (pos,neg) == producers s

theorem located (hit : locate r p n = some s) :
    r.source? = some omega ∧ HistoryOracle.LiveFan r p n ∧
    atNode r p .dupPos = some (producers s).1 ∧ atNode r n .dupNeg = some (producers s).2 := by
  unfold locate at hit
  simp only [guard] at hit
  split at hit <;> try contradiction
  obtain ⟨term,active⟩ := Bool.and_eq_true_iff.mp (by assumption :
    (r.source? == some omega && decide (HistoryOracle.LiveFan r p n)) = true)
  change (atNode r p .dupPos >>= _) = _ at hit
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,hy,site⟩ := Option.bind_eq_some_iff.mp rest
  have check := List.find?_some (p := fun z => (x,y) == producers z) site
  have named : (x,y) = producers s := beq_iff_eq.mp check
  exact ⟨beq_iff_eq.mp term,of_decide_eq_true active,
    (congrArg Prod.fst named) ▸ hx,(congrArg Prod.snd named) ▸ hy⟩

theorem stays (hit : locate r p n = some s) (later : Schedule.Trace (RefFire o) fs r u)
    (skipPair : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n)) (wf : r.net.WellFormed nativeSignature boundary) :
    locate u p n = some s := by
  have live := (located hit).2.1
  obtain ⟨still,_,apart,_⟩ := PropagatedSocket.delay later skipPair wf live
  have pos := SocketCausality.retained later live.2.1 (fun e he => ⟨(apart e he).1,(apart e he).2.1⟩)
  have neg := SocketCausality.retained later live.2.2.1 (fun e he => ⟨(apart e he).2.2.1,(apart e he).2.2.2⟩)
  have src : u.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g)) (RefState.initialNet_steps later.steps)
  simpa [locate,src,still,live,pos,neg] using hit

def query (r : RefState) (p n : Nat) : Option Bool := do
  let s ← locate r p n
  let t ← r.source?
  let start := FiniteSourceHistory.initial t
  let u ← FiniteSourceHistory.step start []
  BindingChoice.select (table r.initialNet start u (producers s).1 (producers s).2)

theorem examples (s : Site) (e : Bool) :
    locate (frontier e) (s.nodes e).1 (s.nodes e).2 = some (s : Contact) := by
  cases s <;> cases e <;> decide +kernel

private def placement (root fnBody argBody : Bool) : Placement := fun path =>
  if path = [] then root else if path = [.fn,.body] then fnBody else argBody

theorem input_eq (A : Placement) : compileRoot A omega =
    compileRoot (placement (A []) (A [.fn,.body]) (A [.arg,.body])) omega := by
  have same : SourcePlacementRecovery.Agrees A (placement (A []) (A [.fn,.body]) (A [.arg,.body])) [] omega := by
    simp [SourcePlacementRecovery.Agrees,omega,ReferenceExamples.dupTerm,placement]
  simp only [compileRoot,rootFragment,SourcePlacementRecovery.emit_eq _ _ _ _ same]

/-- Check the compiler leaves at each of this input's three independently
    annotated applications. Causal names contain no placement constraint. -/
private theorem seed_ports (s : Contact) (A : Placement) (b : Bool) :
    (SocketCausality.feasible (compileRoot A omega) (producers s).1 .dupPos &&
      SocketCausality.feasible (compileRoot A omega) (producers s).2 .dupNeg) = true →
    SocketCausality.socket (compileRoot A omega) (producers s).1 b = some (s.expected b) ∧
    SocketCausality.socket (compileRoot A omega) (producers s).2 b = some (s.expected b) := by
  rw [input_eq A]
  generalize A [] = a
  generalize A [.fn,.body] = f
  generalize A [.arg,.body] = x
  cases s <;> cases b <;> cases a <;> cases f <;> cases x <;> decide +kernel

private theorem seed_decision (s : Contact) (A : Placement) :
    let r := refInit A omega
    let record := SocketCausality.physical r.initialNet (FrontCopySeed.seed r)
    (GroupedRequestOrigins.decision .dupPos .dupNeg (record (producers s).1)
      (record (producers s).2)).getD false = true := by
  let std := refInit (placement (A []) (A [.fn,.body]) (A [.arg,.body])) omega
  have graph : (refInit A omega).initialNet = std.initialNet := input_eq A
  dsimp only
  rw [FrontCopySeed.seed_congr graph,graph]
  unfold std
  generalize A [] = a
  generalize A [.fn,.body] = f
  generalize A [.arg,.body] = x
  cases s <;> cases a <;> cases f <;> cases x <;> decide +kernel

/-- Every reachable prefix exposing these producers has the same ordered
    lexical wires and choice. Previous oracle decisions may be arbitrary. -/
theorem observed (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some s) :
    (∀ i j, table r.initialNet before afterBeta (producers s).1 (producers s).2 i j =
      some (if i = j then s.bindings i else [])) ∧ query r p n = some true ∧ compareRequests r p n = true := by
  obtain ⟨src,live,pos,neg⟩ := located hit
  obtain rfl := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans src)
  have graph := RefState.initialNet_of_steps pre
  have possible := graph ▸ Bool.and_eq_true_iff.mpr
    (And.intro (SocketCausality.feasible_of_extract pos) (SocketCausality.feasible_of_extract neg))
  have ports (b : Bool) := seed_ports s A b possible
  have cells (i j : Bool) : table r.initialNet before afterBeta (producers s).1 (producers s).2 i j =
      some (if i = j then s.bindings i else []) := by
    unfold table
    rw [graph,(ports i).1,(ports j).2]
    change some ((PropagatedSocket.wires before afterBeta (s.expected i)).filter
      (PropagatedSocket.wires before afterBeta (s.expected j)).contains) = _
    rw [source_wires,source_wires]
    cases s <;> cases i <;> cases j <;> decide
  have choose : BindingChoice.select (table r.initialNet before afterBeta (producers s).1 (producers s).2) = some true := by
    apply BindingChoice.select_by_occupancy true (fun i j => by simp [cells])
    intro i j
    unfold BindingChoice.binding
    rw [cells,Patch.supports_ann]
    cases s <;> cases i <;> cases j <;> decide
  have base : r.initialNet = (refInit A omega).initialNet := graph
  refine ⟨cells,?_,?_⟩
  · simpa [query,hit,src,← show before = FiniteSourceHistory.initial omega from rfl,
      OmegaSocketBindings.source_beta] using choose
  · rw [FrontCopyFanHistory.compare_eq ct pre live,FrontCopyReplay.oracle,SocketCausality.records pos,
      SocketCausality.records neg,FrontCopySeed.seed_congr base,base]
    exact seed_decision s A

theorem cross (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (hit : locate r p n = some s) : NestedSpreadReplay.Crosses r p n true
      (fun fallback x a b => (query x a b).getD (fallback x a b)) := by
  obtain ⟨_,source,actual⟩ := observed ct pre hit
  exact NestedSpreadReplay.cross_of_answer ct pre (located hit).2.1 actual (fun _ => by simp [source])

/-- Read the real half-ports by walking the physical frames, independently
    of tree interpretation. All prefixes with these source producers give
    the same ordered bindings, even with different allocated identifiers. -/
theorem native_bindings (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some s) :
    (∀ b, PropagatedSocket.socket r p .dupPos b = some (s.expected b) ∧
      PropagatedSocket.socket r n .dupNeg b = some (s.expected b)) ∧
    (∀ i j, PropagatedSocket.table r before afterBeta p n i j = some (if i = j then s.bindings i else [])) ∧
    ∀ d, PreservesBinding (BindingChoice.binding (PropagatedSocket.table r before afterBeta p n)) d ↔ d = true := by
  obtain ⟨source,_,pos,neg⟩ := located hit
  obtain rfl := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans source)
  have graph := RefState.initialNet_of_steps pre
  have possible := graph ▸ Bool.and_eq_true_iff.mpr
    (And.intro (SocketCausality.feasible_of_extract pos) (SocketCausality.feasible_of_extract neg))
  have seed (b : Bool) := graph.symm ▸ seed_ports s A b possible
  have pins (b : Bool) := And.intro (SocketCausality.direct pos (seed b).1) (SocketCausality.direct neg (seed b).2)
  have same : PropagatedSocket.table r before afterBeta p n =
      table r.initialNet before afterBeta (producers s).1 (producers s).2 := by
    funext i j
    simp only [PropagatedSocket.table,table,(pins i).1,(pins j).2,(seed i).1,(seed j).2]
  obtain ⟨cells,answer,_⟩ := observed ct pre hit
  have bit : BindingChoice.select (table r.initialNet before afterBeta (producers s).1 (producers s).2) = some true := by
    simpa [query,hit,source,← show before = FiniteSourceHistory.initial omega from rfl,
      OmegaSocketBindings.source_beta] using answer
  exact ⟨pins,same ▸ cells,same ▸ ((BindingChoice.select_eq_some_iff ..).mp bit).2⟩

end S8S10.PortOrigin.OmegaSocketCoverage
