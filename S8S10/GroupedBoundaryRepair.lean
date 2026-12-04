import S8S10.SourceReadBoundary
import S8S10.ForkChildSearch
import S8S10.GroupedSourceMachine
import S8S10.FanExchangeGraph

namespace S8S10.PortOrigin.GroupedBoundaryRepair

open Schedule (Steps)
open Source (Addr)
open ForkChildWindow (state source triple)
open SourceReadBoundary (blocked move)
open FrontCopyFanHistory (compareRequests)
open ForkChildReference (Proposal Fork)
open GroupedForkRead (Located cells)

abbrev seed := refInit allLAPP source
abbrev stepAt := NativeCoverageTree.next compareRequests
def actionAt (r : RefState) (m : Trace.Move) := frameOf compareRequests r m.i m.j m.a m.b
def copy : Trace.Move := ⟨15,30,.lam,.dupNeg⟩
def child : Trace.Move := ⟨33,9,.dupPos,.dupNeg⟩
def late := stepAt state copy
def childFirst := stepAt (stepAt state child) copy
def copyFirst := stepAt late child

private theorem closed : source.Closed := by
  simp [ForkChildWindow.source,triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

private def fork (id : Nat) (present : (Compiler.CompiledForks.rootLookup allLAPP source id).isSome) : Fork :=
  ⟨id,(Compiler.CompiledForks.rootLookup allLAPP source id).get present⟩

def rootFork : Proposal := ⟨fork 4 (by decide),fork 8 (by decide),[],triple⟩
def childFork : Proposal := ⟨fork 4 (by decide),fork 9 (by decide),[(true,fork 8 (by decide))],triple⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem located_root : Located blocked 16 8 source rootFork := by
  constructor
  · unfold HistoryOracle.LiveFan ActiveAt Net.HasWire; decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · intro e mem; cases mem
  all_goals first | rfl | decide +kernel | intro i; cases i <;> decide +kernel

private theorem original_child : ForkChildReference.Valid state 33 9 source childFork :=
  ForkChildReference.example_valid

/-- The first grouped COMM creates the residual positive fan later found
    at the proper child of the same compiled binder tree. -/
theorem root_native : RefFire compareRequests blocked (actionAt blocked move) state := by
  have nextEq : stepAt blocked move = state := by
    change _ = ReferenceDriver.tick compareRequests blocked
    obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
      (nativeRhs_total .dupPos .dupNeg rfl rfl (compareRequests blocked 16 8))
    simp [ReferenceDriver.tick,ReferenceDriver.next,SourceReadBoundary.only_move,
      stepAt,NativeCoverageTree.next,move,rule]
  exact nextEq ▸ SourceReadBoundary.available compareRequests

private theorem toChild : Schedule.Trace (RefFire compareRequests)
    (blocked.past.reverse ++ [actionAt blocked move]) seed state :=
  SourceReadBoundary.nativePrefix.append (.cons root_native .nil)

theorem root_read : GroupedForkRead.Read source blocked 16 8 [] (cells rootFork) :=
  GroupedForkRead.read_initial closed SourceReadBoundary.nativePrefix.steps located_root

theorem child_read : GroupedForkRead.Read source state 33 9 [] (cells childFork) :=
  GroupedForkRead.read_initial closed toChild.steps (GroupedForkRead.of_valid original_child)

/-- The root rectangle splits the argument body's three occurrences 1+2.
    The proper child takes its last two, now split 1+1. Each lambda mark
    retains the outer use which selected this copy of T. -/
def wire (row : Bool) (inside : Addr) : Development.Mark × Development.Mark :=
  let copyAt : Addr := [.fn,.body,if row then .arg else .fn]
  (⟨[.arg,.body] ++ inside,[copyAt]⟩,⟨[.arg],[copyAt]⟩)

def occurrences (atChild col : Bool) : List Addr :=
  if atChild then (if col then [[.arg]] else [[.fn,.arg]])
  else if col then [[.fn,.arg],[.arg]] else [[.fn,.fn]]

theorem tables (i j : Bool) :
    cells rootFork i j = some ((occurrences false j).map (wire i)) ∧
    cells childFork i j = some ((occurrences true j).map (wire i)) := by
  cases i <;> cases j <;> decide +kernel

/-- All finite native delays which leave the child active preserve the
    same marked source table. No assumption about other fan encounters. -/
theorem after_delay (path : Schedule.Trace (RefFire compareRequests) fs state u)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (33,9)) :
    GroupedForkRead.Read source u 33 9 [] (cells childFork) ∧
    compareRequests u 33 9 = false := by
  have pre := (toChild.append path).steps
  have loc := original_child.delay path skip (reference_compiled_wellFormed closed toChild.steps)
  have seen := GroupedForkRead.read_initial closed pre (GroupedForkRead.of_valid loc)
  exact ⟨seen,GroupedForkRead.agrees closed pre seen (GroupedForkRead.select closed pre seen)⟩

private theorem enabled :
    copy ∈ First.moves state.net ∧ child ∈ First.moves state.net ∧
    copy ∈ First.moves (stepAt state child).net ∧ child ∈ First.moves late.net := by decide +kernel

private theorem native_step (yes : m ∈ First.moves r.net) :
    RefFire compareRequests r (actionAt r m) (stepAt r m) := NativeCoverageTree.next_fire yes

private theorem copyFirstPath : Schedule.Trace (RefFire compareRequests)
    [actionAt state copy,actionAt late child] state copyFirst :=
  .cons (native_step enabled.1) (.cons (native_step enabled.2.2.2) .nil)

private theorem childFirstPath : Schedule.Trace (RefFire compareRequests)
    [actionAt state child,actionAt (stepAt state child) copy] state childFirst :=
  .cons (native_step enabled.2.1) (.cons (native_step enabled.2.2.1) .nil)

private def containsWires (ws vs : List Wire) :=
  ws.all fun w => vs.contains w || vs.contains (w.2,w.1)

private theorem subset {g v : Net α} (h : containsWires g.wires v.wires = true) :
    ∀ a b, g.HasWire a b → v.HasWire a b := by
  have wire (a b : Endpoint) (mem : (a,b) ∈ g.wires) : v.HasWire a b := by
    have yes := Bool.or_eq_true_iff.mp (List.all_eq_true.mp h (a,b) mem)
    exact yes.imp List.contains_iff_mem.mp List.contains_iff_mem.mp
  intro a b pair
  exact pair.elim (wire a b) (fun mem => (wire b a mem).symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Compare the actual local-key nets after the two orders. Fresh IDs
    differ by exchanging the two four-node allocation blocks. Wires are
    compared in either orientation without erasing their socket indices. -/
theorem same_graph :
    graphOf (FrontCopyReplay.decode copyFirst) = graphOf (FrontCopyReplay.decode childFirst) := by
  let swap := FanExchangeGraph.swap state.net.nextId
  let a := (FrontCopyReplay.decode copyFirst).renameNodes swap
  let b := FrontCopyReplay.decode childFirst
  have ok : (FanNativeWires.ends a.wires).Nodup ∧ (FanNativeWires.ends b.wires).Nodup ∧
      a.nodes.Perm b.nodes ∧ containsWires a.wires b.wires = true ∧ containsWires b.wires a.wires = true := by
    decide +kernel
  obtain ⟨aw,bw,nd,fwd,back⟩ := ok
  refine (graphOf_rename _ swap swap (FanExchangeGraph.swap_swap _) (FanExchangeGraph.swap_swap _)).trans ?_
  exact ContractWirePath.graphOf_eq_of_wires aw bw nd (fun i j => ⟨subset fwd i j,subset back i j⟩)

theorem same_read (depth : Nat) : FrontCopyTerminal.atFuel copyFirst depth = FrontCopyTerminal.atFuel childFirst depth := by
  rw [FrontCopyTerminal.finite_read closed (toChild.append copyFirstPath).steps,
    FrontCopyTerminal.finite_read closed (toChild.append childFirstPath).steps,same_graph]

private theorem certifiedFan (reached : Steps (RefStep compareRequests) k seed r)
    (live : HistoryOracle.LiveFan r p n) (read : GroupedForkRead.Read source r p n xs rows) :
    let m : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    GroupedSourceMachine.Fires source r (actionAt r m) (stepAt r m) := by
  let m : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  have edge := native_step (m := m) ((First.mem_moves ..).mpr live)
  have choice := GroupedForkRead.select closed reached read
  have actual := GroupedForkRead.agrees closed reached read choice
  apply GroupedSourceMachine.of_grouped edge
  intro b paired
  have same : false = b := by simpa [actionAt,frameOf,m,actionOf,actual] using paired
  exact ⟨xs,rows,read,choice.trans (congrArg some same)⟩

theorem root_strict : GroupedSourceMachine.Fires source blocked (actionAt blocked move) state := by
  have choice := GroupedForkRead.select closed SourceReadBoundary.nativePrefix.steps root_read
  have actual := GroupedForkRead.agrees closed SourceReadBoundary.nativePrefix.steps root_read choice
  apply GroupedSourceMachine.of_grouped root_native
  intro b paired
  have same : false = b := by simpa [actionAt,move,frameOf,actionOf,actual] using paired
  exact ⟨[],_,root_read,choice.trans (congrArg some same)⟩

theorem first_ten : Schedule.Trace (GroupedSourceMachine.Fires source)
    (blocked.past.reverse ++ [actionAt blocked move]) seed state :=
  (GroupedSourceMachine.old_trace SourceReadBoundary.strictPrefix).append (.cons root_strict .nil)

/-- The proof can cross the child after an arbitrary finite permitted
    delay. Its root-beta script, concrete four lists, and required bit are
    independent of the other interactions in the given prefix. -/
theorem delayed_crossing (path : Schedule.Trace (GroupedSourceMachine.Fires source) fs state u)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (33,9)) :
    GroupedForkRead.Read source u 33 9 [] (cells childFork) ∧
    (∀ d, PreservesBinding (BindingChoice.binding (cells childFork)) d ↔ d = false) ∧
    GroupedSourceMachine.Fires source u (actionAt u child) (stepAt u child) := by
  have native := ((SourceTableSemantics.explained_iff GroupedSourceMachine.compatible closed toChild.steps).mp path).1
  have reach := (toChild.append native).steps
  have read := (after_delay native skip).1
  have loc := original_child.delay native skip (reference_compiled_wellFormed closed toChild.steps)
  exact ⟨read,((BindingChoice.select_eq_some_iff ..).mp (GroupedForkRead.select closed reach read)).2,
    certifiedFan reach loc.active read⟩

private theorem move_window (pre : Steps (RefStep compareRequests) k seed r) (live : HistoryOracle.LiveFan r p n)
    (donor : Steps (RefStep compareRequests) l seed u) (loc : Located u a b source m)
    (found : SocketCausality.atNode r p .dupPos = some m.positive) :
    GroupedForkRead.Read source r p n [] (cells m) := by
  obtain ⟨both,_⟩ := OnePrincipalCorrespondence.waiting (side := .pos) closed donor pre loc.active live loc.positive found
  exact GroupedForkRead.read_initial closed pre
    (loc.move ((RefState.initialNet_steps donor).trans (RefState.initialNet_steps pre).symm) live (both .pos) (both .neg))

/-- An arbitrarily scheduled prefix may expose either crossing with different
    handles. Its positive producer alone identifies the opposite principal,
    all four binding lists on every successful grouped source script, and an
    enabled source-certified COMM. -/
theorem by_producer (atChild : Bool) (pre : Schedule.Trace (GroupedSourceMachine.Fires source) fs seed r)
    (live : HistoryOracle.LiveFan r p n)
    (found : SocketCausality.atNode r p .dupPos = some (if atChild then childFork else rootFork).positive) :
    let proposal := if atChild then childFork else rootFork
    let m : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    GroupedForkRead.Read source r p n [] (cells proposal) ∧
    (∀ xs table, GroupedForkRead.Read source r p n xs table → table = cells proposal) ∧
    (actionAt r m).action.pairing = some false ∧ GroupedSourceMachine.Fires source r (actionAt r m) (stepAt r m) := by
  have path := ((SourceTableSemantics.explained_iff GroupedSourceMachine.compatible closed (.nil (s := seed))).mp pre).1.steps
  have seen : GroupedForkRead.Read source r p n [] (cells (if atChild then childFork else rootFork)) := by
    cases atChild with
    | false => exact move_window path live SourceReadBoundary.nativePrefix.steps located_root found
    | true => exact move_window path live toChild.steps (GroupedForkRead.of_valid original_child) found
  have bit := GroupedForkRead.agrees closed path seen (GroupedForkRead.select closed path seen)
  exact ⟨seen,fun _ _ h => GroupedForkRead.agreement h seen,by simp [actionAt,frameOf,actionOf,bit],
    certifiedFan path live seen⟩

private theorem strictCopy (enabledAt : copy ∈ First.moves r.net) :
    GroupedSourceMachine.Fires source r (actionAt r copy) (stepAt r copy) := by
  apply GroupedSourceMachine.of_grouped (native_step enabledAt)
  intro b bit; cases bit

/-- The two scheduled lists use the actual residuals after the first COMM.
    They end with equal retained-key graphs, including all auxiliary ports. -/
theorem both_orders :
    Schedule.Trace (GroupedSourceMachine.Fires source)
      ((blocked.past.reverse ++ [actionAt blocked move]) ++
        [actionAt state copy,actionAt late child]) seed copyFirst ∧
    Schedule.Trace (GroupedSourceMachine.Fires source)
      ((blocked.past.reverse ++ [actionAt blocked move]) ++
        [actionAt state child,actionAt (stepAt state child) copy]) seed childFirst ∧
    graphOf (FrontCopyReplay.decode copyFirst) = graphOf (FrontCopyReplay.decode childFirst) := by
  have pause : Schedule.Trace (GroupedSourceMachine.Fires source) [actionAt state copy] state late :=
    .cons (strictCopy enabled.1) .nil
  have later := (delayed_crossing pause (by simp [actionAt,frameOf,copy])).2.2
  have straight := certifiedFan toChild.steps original_child.active child_read
  exact ⟨first_ten.append (pause.append (.cons later .nil)),
    first_ten.append (.cons (show GroupedSourceMachine.Fires source state (actionAt state child) (stepAt state child) from straight)
      (.cons (strictCopy enabled.2.2.1) .nil)),same_graph⟩

end S8S10.PortOrigin.GroupedBoundaryRepair
