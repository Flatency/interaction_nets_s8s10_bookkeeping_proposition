import S8S10.PublicPrefixReplay
import S8S10.ReferenceIteration

namespace S8S10.PortOrigin.ForkChildWindow

open Source (Addr)
open Compiler.CompiledForks (rootLookup)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace)
open FiniteSourceHistory (initial step)
open SocketCausality (atNode groups)

/-- The outer D copies a three-use lambda. The right output of its first
    binder crossing still faces a proper child of the original binder tree. -/
def triple : Term := .lam (.app (.app (.var 0) (.var 0)) (.var 0))
def source := Term.app ReferenceExamples.dupTerm triple
def state := Nat.repeat (ReferenceDriver.tick compareRequests) 10 (refInit allLAPP source)

private theorem closed : source.Closed := by simp [source,triple,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
theorem reached : ∃ l, Steps (RefStep compareRequests) l (refInit allLAPP source) state :=
  ReferenceDriver.repeat_prefix .. 

private theorem live : HistoryOracle.LiveFan state 33 9 := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

/-- From the current output backwards, each layer gives the COMM column
    and the negative input it crossed. Output slots are local to the patch. -/
def follow (start : SocketCausality.Tree) : List (Bool × SocketCausality.Tree) → SocketCausality.Tree
  | [] => start
  | (b,fork) :: rest => DynamicBinderAncestry.commOut (2+b.toNat) (follow start rest) fork

theorem rows_along (g : Net Tag) (start : SocketCausality.Tree) (chain : List (Bool × SocketCausality.Tree)) (i : Bool) :
    groups g (follow start chain) i = groups g start i := by
  induction chain with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨b,fork⟩ := head
    cases b <;> cases i <;> exact ih

open GroupedRequestOrigins (Label)
open SocketCausality (physical)

/-- The corresponding physical request survives on exactly these outputs,
    for arbitrary parent records, including a missing request. -/
theorem request_along (g : Net Tag) (seed : FrontCopyReplay.Labels)
    (start : SocketCausality.Tree) (chain : List (Bool × SocketCausality.Tree)) :
    (physical g seed (follow start chain)).bind Label.request = (physical g seed start).bind Label.request := by
  induction chain with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨b,fork⟩ := head
    rw [← ih]
    simp only [follow,DynamicBinderAncestry.commOut,physical]
    generalize physical g seed (follow start rest) = pos
    generalize physical g seed fork = neg
    cases pos with
    | none => cases b <;> cases neg with
              | none => rfl
              | some z => cases z <;> rfl
    | some x =>
      cases x <;> cases b <;> cases neg with
      | none => rfl
      | some z => cases z <;> rfl

private theorem start_feasible {g : Net Tag} {start : SocketCausality.Tree}
    (chain : List (Bool × SocketCausality.Tree)) (ok : SocketCausality.feasible g (follow start chain) .dupPos = true) :
    SocketCausality.feasible g start .dupPos = true := by
  induction chain with
  | nil => exact ok
  | cons head rest ih => exact ih (DynamicBinderAncestry.inputs ok).1

/-- Crossing any number of intermediate forks leaves the original moving
    request on the positive side. Distinct lexical owners therefore force
    the local machine's comparison for the still-original negative fork. -/
theorem local_comm (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (chain : List (Bool × SocketCausality.Tree))
    (left : atNode r p .dupPos = some (follow (DynamicBinderAncestry.lamOut 2
      (.input (.lambda obj)) (.input (.fork outerOwner divider))) chain))
    (right : atNode r n .dupNeg = some (.input (.fork innerOwner splitAt)))
    (apart : outerOwner ≠ innerOwner) : FrontCopyReplay.oracle r p n = false := by
  have start := start_feasible chain (SocketCausality.feasible_of_extract left)
  have parents := DynamicBinderAncestry.inputs start
  have lam := SocketCausality.lambda_seed ct pre parents.1
  obtain ⟨q,qrec,oq,_⟩ := SocketCausality.fork_seed ct pre parents.2
  obtain ⟨z,zrec,oz,_⟩ := SocketCausality.fork_seed ct pre (SocketCausality.feasible_of_extract right)
  have pos : (FrontCopyReplay.records r p .dupPos).bind Label.request = some q := by
    rw [SocketCausality.records left,request_along]
    rw [DynamicBinderAncestry.lamOut,physical,lam,qrec]
    rfl
  have neg := (SocketCausality.records right).trans zrec
  simp [FrontCopyReplay.oracle,GroupedRequestOrigins.decision,pos,neg,Label.request,oq,oz,apart]

private def forks := rootLookup allLAPP source
private def outer := (forks 4).get (by decide)
private def inner := (forks 9).get (by decide)

theorem inherited :
    let x := SocketCausality.Tree.input (.lambda [.arg])
    let q := SocketCausality.Tree.input (.fork [.fn] [.fn,.body,.arg])
    let parent := SocketCausality.Tree.input (.fork [.arg] [.arg,.body,.fn,.arg])
    atNode state 33 .dupPos = some (DynamicBinderAncestry.commOut 3 (DynamicBinderAncestry.lamOut 2 x q) parent) ∧
    atNode state 9 .dupNeg = some (.input (.fork [.arg] [.arg,.body,.arg])) ∧
    CompilerForkPath.edge state.initialNet forks 8 true 9 = true := by decide +kernel

/-- A socket group has to lie under the supplied binder body before its
    positions can be used in a source substitution. -/
def relative (r : RefState) (id : Nat) (tag : Tag) (owner : Addr) (branch : Bool) := do
  let tree ← atNode r id tag
  let xs ← groups r.initialNet tree branch
  let body : Addr := owner ++ [Branch.body]
  xs.mapM fun x => do
    guard (body.isPrefixOf x)
    return x.drop body.length

private theorem positions (i : Bool) :
    relative state 33 .dupPos [.fn] i = some (CompilerForkPath.arm outer i) ∧
    relative state 9 .dupNeg [.arg] i = some (CompilerForkPath.arm inner i) := by
  let obj := SocketCausality.Tree.input (.lambda [.arg])
  let request := SocketCausality.Tree.input (.fork [.fn] [.fn,.body,.arg])
  let root := DynamicBinderAncestry.lamOut 2 obj request
  let parent := SocketCausality.Tree.input (.fork [.arg] [.arg,.body,.fn,.arg])
  have pos : atNode state 33 .dupPos = some (follow root [(true,parent)]) := inherited.1
  constructor
  · unfold relative
    rw [pos]
    simp only [Option.bind_eq_bind,Option.bind_some,rows_along]
    cases i <;> decide +kernel
  · cases i <;> decide +kernel

/-- Read a source rectangle at an original beta cut. Both coordinate lists
    are read from the current ports and checked against their binder paths. -/
def probe (r : RefState) (p n : Nat) (cut owner : Addr) (i j : Bool) := do
  let t ← r.source?
  let u ← step (initial t) cut
  let rows ← relative r p .dupPos (cut ++ [Branch.fn]) i
  let cols ← relative r n .dupNeg ((cut ++ [Branch.arg]) ++ owner) j
  SourceEventCells.nestedProbe u cut owner (fun _ => rows) (fun _ => cols) i j

theorem source_rectangle (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (outerFork : rootLookup A t outerId = some d) (innerFork : rootLookup A t innerId = some e)
    (fn : d.owner = cut ++ [.fn]) (arg : e.owner = (cut ++ [.arg]) ++ owner)
    (redex : Source.subtermAt t cut = some (.app (.lam d.body) actual))
    (ports : ∀ i, relative r p .dupPos d.owner i = some (CompilerForkPath.arm d i) ∧
      relative r n .dupNeg e.owner i = some (CompilerForkPath.arm e i)) :
    (∀ i j, probe r p n cut owner i j = some (SourceEventCells.pairs
      (CompilerForkPath.arm d i) (CompilerForkPath.arm e j))) ∧
    BindingChoice.select (probe r p n cut owner) = some false := by
  obtain ⟨u,fire,cells,choice⟩ := CompiledForkCells.nested_forks outerFork innerFork fn arg redex
  have eq : probe r p n cut owner = SourceEventCells.nestedProbe u cut owner
      (CompilerForkPath.arm d) (CompilerForkPath.arm e) := by
    funext i j
    simp [probe,RefState.source_of_steps ct pre,fire,← fn,← arg,(ports i).1,(ports j).2,
      SourceEventCells.nestedProbe]
  exact ⟨eq ▸ cells,eq ▸ choice⟩

abbrev table (r : RefState) (p n : Nat) := probe r p n [] []

theorem rectangle :
    (∀ i j, table state 33 9 i j = some (SourceEventCells.pairs
      (CompilerForkPath.arm outer i) (CompilerForkPath.arm inner j))) ∧
    BindingChoice.select (table state 33 9) = some false := by
  obtain ⟨_,pre⟩ := reached
  exact source_rectangle closed pre (show forks 4 = some outer from (Option.some_get _).symm)
    (show forks 9 = some inner from (Option.some_get _).symm) (actual := triple)
    (by decide) (by decide) (by decide) positions

/-- Neither frozen nor dynamic-binder search can produce a source window
    at this child, for any budget. Both public completions can still differ
    at these principals, even though the actual source rectangle forces COMM. -/
theorem missing (v : PublicPrefixReplay.Observers) :
    (∀ budget, SourcePrefixReplay.bounded (PublicPrefixReplay.base v) budget state 33 9 = none) ∧
    ∀ b, ∃ f u, RefFire (PublicPrefixReplay.reference v (fun _ _ _ => b = true)) state f u ∧
      (f.positiveId,f.negativeId) = (33,9) ∧ f.action.pairing = some b := by
  obtain ⟨_,pre⟩ := reached
  let inputs : PublicPrefixReplay.Observers := ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩
  have old : PublicPrefixReplay.base v state 33 9 = none :=
    (PublicPrefixReplay.base_eq v inputs closed pre).trans (by decide +kernel)
  have x : DynamicBinderMeeting.locate state 33 9 = none := by decide +kernel
  have y : FrozenFanContact.locate state 33 9 = none := by decide +kernel
  have absent (ms : List Addr) (b : Bool) : ¬ FanBindingSearch.Witness state 33 9 ms b := by
    cases b <;> simp [FanBindingSearch.Witness,DynamicBinderMeeting.query,FrozenFanContact.query,x,y]
  have off : FanBindingSearch.support state 33 9 = none := by
    cases h : FanBindingSearch.support state 33 9 with
    | none => rfl
    | some b => obtain ⟨ms,hit⟩ := FanBindingSearch.support_iff.mp h; exact (absent ms b hit).elim
  refine ⟨?_,fun b => PublicPrefixReplay.unresolved_choices v closed pre live
    (by simp [SourcePrefixReplay.semantic,old,off]) b⟩
  intro budget
  cases h : FanBindingSearch.answer state 33 9 budget with
  | none => simp [SourcePrefixReplay.bounded,old,h]
  | some b => obtain ⟨ms,_,hit⟩ := FanBindingSearch.answer_iff.mp h; exact (absent ms b hit).elim

end S8S10.PortOrigin.ForkChildWindow
