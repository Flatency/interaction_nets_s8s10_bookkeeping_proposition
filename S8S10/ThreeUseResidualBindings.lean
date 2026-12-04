import S8S10.ThreeUseBindings
import S8S10.ReferenceContinuation

namespace S8S10.PortOrigin.ThreeUseResidualBindings

open Source (Addr)
open ThreeUseLocalDomain (source)
open ThreeUseBindings (Use Origin use₁ use₂)

private def initial : RefState := ⟨compileRoot allLAPP source,[]⟩
private def beforeLower : List Trace.Move :=
  [⟨1,0,.lapp,.nfrcNeg⟩,⟨2,8,.lam,.app⟩,⟨7,5,.lam,.dupNeg⟩,
   ⟨3,9,.lapp,.nfrcNeg⟩,⟨4,14,.lapp,.app⟩,⟨10,16,.lam,.app⟩]
private def before := Trace.runScript initial beforeLower
private def spread : Trace.Move := ⟨11,6,.lam,.dupNeg⟩
def delayed := spread.fire before

private instance (g : Net Tag) (p n : Nat) (a b : Tag) : Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- The seven-step physical counterexample and the native prefix have exactly
    the same surviving graph. Its pending upper pair is the original pair. -/
theorem delayed_reachable (o : Oracle) :
    Schedule.Steps (RefStep o) 7 initial delayed ∧
    delayed.net = LocalRequestReflection.erase ThreeUseLocalDomain.stopped ∧
    ActiveAt nativeSignature delayed.net 12 13 .dupPos .dupNeg :=
  ⟨Trace.script_reachable o initial (beforeLower ++ [spread]) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

/-- All frames after the original spread preserve its two fronts. The lower
    request retains its numbered ports down to the frame that consumes it. -/
theorem retained :
    (delayed.past.take 4).all (fun f =>
      [12,13].all fun id => f.positiveId != id && f.negativeId != id) = true ∧
    before.past.all (fun f => f.positiveId != spread.j && f.negativeId != spread.j &&
      f.before.nodes.lookup spread.j == some .dupNeg) = true := by decide +kernel

/-- Pick a native patch by evaluating the source binding table. The bit
    argument to the native contraction is obtained only from that table. -/
private def fromTable (r : RefState) (p n : Nat) (table : Bool → Bool → Option (List SourceWindowBinding.Wire)) :
    Option RefState := do
  let bit ← BindingChoice.select table
  let rhs ← nativeRhs bit .dupPos .dupNeg
  let f := frameOf (fun _ _ _ => bit) r p n .dupPos .dupNeg
  return ⟨contract nativeSignature r.net p n .dupPos .dupNeg rhs,f :: r.past⟩

private theorem fromTable_fire (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (used : fromTable r p n q = some t) :
    ∃ bit, BindingChoice.select q = some bit ∧ RefStep (fun _ _ _ => bit) r t := by
  obtain ⟨bit,answer,rest⟩ := Option.bind_eq_some_iff.mp used
  obtain ⟨rhs,patch,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨bit,answer,_,RefFire.fire (oracle := fun _ _ _ => bit) live patch⟩

private def advanceUpper := fromTable delayed 12 13 ThreeUseBindings.table
private theorem upper_ok : advanceUpper.isSome = true := by decide +kernel
def lowerState := advanceUpper.get upper_ok

theorem delayed_step :
    ∃ bit, BindingChoice.select ThreeUseBindings.table = some bit ∧
      RefStep (fun _ _ _ => bit) delayed lowerState :=
  fromTable_fire (delayed_reachable (fun _ _ _ => false)).2.2 (Option.some_get upper_ok).symm

theorem lower_active : ActiveAt nativeSignature lowerState.net 20 21 .dupPos .dupNeg := by decide +kernel

private def locations := syntaxLocations initial.net [] (.port 0 0) source

/-- Follow the newly copied lambda's pre-existing auxiliary to its parent
    front. The parent's original branch is reconstructed at the upper birth.
    The original parent fork wire and child leaves identify this refinement. -/
private def parentGroup (aux : Nat) : Option Origin := do
  let .port parent slot ← Readback.mate before.net (.port spread.i (aux+1)) | none
  let parentView ← ThreeUseBindings.front parent slot
  let .port upper upperSlot ← Readback.mate initial.net (.port spread.j 0) | none
  let owner ← ThreeUseBindings.owner upper
  let full ← ThreeUseBindings.leaves source locations owner initial.net (initial.net.nodes.length+1) (.port upper upperSlot)
  guard (parentView.group == full && slot == upperSlot)
  return parentView

/-- Local RHS wiring selects the lower request's branch. Check its real
    copy/object sockets before and after the spread and its front's survival
    across the upper ANN. Then read only the corresponding source subtree. -/
def lowerFront (id slot : Nat) : Option Origin := do
  let rhs ← nativeRhs false spread.a spread.b
  let base := before.net.nextId
  guard (base ≤ id)
  let rel := id-base
  let .pin aux ← Readback.mate rhs (.port rel 0) | none
  let side ← match aux with
    | 0 => some LamSide.binder
    | 1 => some LamSide.body
    | _ => none
  let parent ← parentGroup aux
  guard (parent.side == side)
  let .port copy k ← Readback.mate rhs (.port rel slot) | none
  guard (rhs.nodes.lookup copy == some .lam && k == aux+1)
  let .pin pin ← Readback.mate rhs (.port copy 0) | none
  guard (pin == 2 || pin == 3)
  let branch := pin-1
  let dst ← Readback.mate before.net (.port spread.j branch)
  let copyId := base+copy
  guard (Readback.mate delayed.net (.port copyId 0) == some dst &&
    Readback.mate delayed.net (.port id slot) == some (.port copyId k) &&
    Readback.mate lowerState.net (.port id slot) == some (.port copyId k) &&
    lowerState.net.nodes.lookup copyId == some .lam)
  let .port upper _ ← Readback.mate initial.net (.port spread.j 0) | none
  let owner ← ThreeUseBindings.owner upper
  let uses ← ThreeUseBindings.leaves source locations owner initial.net (initial.net.nodes.length+1) (.port spread.j branch)
  guard (uses.all fun u => parent.group.contains u)
  return ⟨parent.object,side,uses⟩

theorem lower_origins (i : Bool) :
    let uses := [if i then use₂ else use₁]
    lowerFront 20 (Trace.slot i) = some ⟨[.arg],.binder,uses⟩ ∧
      lowerFront 21 (Trace.slot i) = some ⟨[.arg],.body,uses⟩ := by
  cases i <;> decide +kernel

def lower_table (i j : Bool) : Option (List SourceWindowBinding.Wire) := do
  ThreeUseBindings.groupRead source (← ThreeUseBindings.contractum)
    (← lowerFront 20 (Trace.slot i)) (← lowerFront 21 (Trace.slot j))

def lowerWire (i : Bool) := ThreeUseBindings.wire (if i then [.arg] else [.fn,.arg])

theorem lower_cells (i j : Bool) :
    lower_table i j = some (if i == j then [lowerWire i] else []) := by
  cases i <;> cases j <;> decide +kernel

/-- Refining the right group distributes its existing two lexical wires.
    No further source substitution is needed to account for their origins. -/
theorem parent_cell_partition :
    ThreeUseBindings.table true true =
      (do return (← lower_table false false) ++ (← lower_table true true)) ∧
    lowerWire false ≠ lowerWire true := by
  rw [lower_cells,lower_cells,ThreeUseBindings.cells.2.2.2.1]
  exact ⟨rfl,ThreeUseBindings.cells.2.2.2.2⟩

theorem lower_selects_ann : BindingChoice.select lower_table = some true :=
  SourceWindowBinding.select_routes true (fun i _ => lowerWire i)
    (fun i j => by simpa only [Patch.supports_ann] using lower_cells i j)

/-- Keep the first marked contractum when the whole supplied source prefix
    is legal. A later beta may erase one of the observed copies entirely. -/
def savedFirst : List Addr → Option Development.Marked
  | [] => none
  | p :: ps => do
    let part ← FiniteSourceHistory.step (FiniteSourceHistory.initial source) p
    let _ ← FiniteSourceHistory.run part ps
    return part

theorem savedFirst_eq (moves : List Addr) (nonempty : moves ≠ [])
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some last) :
    savedFirst moves = ThreeUseBindings.contractum := by
  cases moves with
  | nil => contradiction
  | cons p ps =>
    obtain ⟨part,first,rest⟩ := Option.bind_eq_some_iff.mp legal
    have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨part,first⟩
    have root : FiniteSourceHistory.redexAddresses (FiniteSourceHistory.initial source) = [[]] := by decide
    rw [root] at mem
    obtain rfl := List.mem_singleton.mp mem
    change (FiniteSourceHistory.step (FiniteSourceHistory.initial source) []).bind
      (fun u => (FiniteSourceHistory.run u ps).bind (fun _ => some u)) =
      FiniteSourceHistory.step (FiniteSourceHistory.initial source) []
    rw [first]
    change (FiniteSourceHistory.run part ps).bind (fun _ => some part) = some part
    rw [rest]
    rfl

/-- Both tables use the same retained event and guard the physical reads
    separately. The scripts may stop at different source trees. -/
def fromSource (moves : List Addr) (front : Nat → Nat → Option Origin)
    (p n : Nat) (i j : Bool) := do
  ThreeUseBindings.groupRead source (← savedFirst moves)
    (← front p (Trace.slot i)) (← front n (Trace.slot j))

theorem source_tables (moves : List Addr) (nonempty : moves ≠ [])
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some last) :
    fromSource moves ThreeUseBindings.front 12 13 = ThreeUseBindings.table ∧
    fromSource moves lowerFront 20 21 = lower_table := by
  constructor <;> funext i j <;> simp only [fromSource,savedFirst_eq moves nonempty legal] <;> rfl

private def advanceLower := fromTable lowerState 20 21 lower_table
private theorem lower_ok : advanceLower.isSome = true := by decide +kernel
def afterLower := advanceLower.get lower_ok

theorem lower_step :
    ∃ bit, BindingChoice.select lower_table = some bit ∧
      RefStep (fun _ _ _ => bit) lowerState afterLower :=
  fromTable_fire lower_active (Option.some_get lower_ok).symm

private def suffix : List Trace.Move :=
  [⟨18,17,.lam,.app⟩,⟨19,15,.lam,.nfrcNeg⟩,⟨21,22,.nfrcPos,.nfrcNeg⟩]

def finalState := Trace.runScript afterLower suffix

def fanAnswers (past : List Frame) := past.reverse.filterMap (fun f => f.action.pairing)

/-- This complete native execution contains exactly the two queried fan
    interactions. The decoded patches are derived before the trace is joined. -/
theorem complete :
    ∃ o, Schedule.Steps (RefStep o) 12 initial finalState ∧ Schedule.Terminal (RefStep o) finalState ∧
      ReadsRoot finalState.net (.lam (.var 0)) ∧
      fanAnswers finalState.past = [BindingChoice.select ThreeUseBindings.table,
        BindingChoice.select lower_table].filterMap id := by
  obtain ⟨upper,_,stepUpper⟩ := delayed_step
  obtain ⟨lower,_,stepLower⟩ := lower_step
  have head := (delayed_reachable (fun _ _ _ => upper)).1.snoc stepUpper
  have tail := Schedule.Steps.cons stepLower
    (Trace.script_reachable (fun _ _ _ => lower) afterLower suffix (by decide +kernel))
  obtain ⟨o,steps⟩ := join_reference_runs head tail
  refine ⟨o,steps,(ref_terminal_iff o finalState).mpr ?_,⟨4,by decide +kernel⟩,by decide +kernel⟩
  intro p n a b pair
  have clear : ∀ x ∈ finalState.net.nodes, ∀ y ∈ finalState.net.nodes,
      ¬ ActiveAt nativeSignature finalState.net x.1 y.1 x.2 y.2 := by decide +kernel
  exact clear (p,a) pair.2.1 (n,b) pair.2.2.1 pair

/-- Look through a node's uninterrupted residence to its producer. Nodes
    freshly allocated at a later firing cannot inherit the earlier history. -/
private def kept (f : Frame) (id : Nat) (tag : Tag) : Bool :=
  f.before.nodes.lookup id == some tag && f.positiveId != id && f.negativeId != id

def pairBirth (p n : Nat) : List Frame → Option (Frame × List Frame)
  | [] => none
  | f :: older =>
    if RepeatedRecognition.atBirth f p n then some (f,older)
    else if RepeatedRecognition.survived f p n then pairBirth p n older else none

private def copyBirth (id : Nat) : List Frame → Option (Frame × List Frame × Nat)
  | [] => none
  | f :: older => do
    if kept f id .lam then return ← copyBirth id older
    guard (f.action.positive == .lam && f.action.negative == .dupNeg && f.before.nextId ≤ id)
    let rhs ← nativeRhs false .lam .dupNeg
    let rel := id-f.before.nextId
    guard (rhs.nodes.lookup rel == some .lam)
    let .pin pin ← Readback.mate rhs (.port rel 0) | none
    guard (pin == 2 || pin == 3)
    return (f,older,pin-1)

private def originalLambda (id : Nat) (past : List Frame) : Option Addr := do
  guard (initial.net.nodes.lookup id == some .lam && past.all (fun f => kept f id .lam))
  locations.lookup (.lambda id)

private def originalFork (id : Nat) (past : List Frame) : Bool :=
  initial.net.nodes.lookup id == some .dupNeg && past.all (fun f => kept f id .dupNeg)

/-- A physical pair's producer determines the request, the source lambda, and
    whether the copied object is the original argument or an earlier physical
    copy. The lookup does not compare answers, auxiliary origins, or final IDs. -/
private structure OriginEvent where
  birth : Frame
  owner : Addr
  object : Addr
  refined : Bool

private def event (past : List Frame) (p n : Nat) : Option OriginEvent := do
  let (f,older) ← pairBirth p n past
  let req := f.negativeId
  guard (originalFork req older &&
    Readback.mate f.before (.port f.positiveId 0) == some (.port req 0))
  let .port parent slot ← Readback.mate initial.net (.port req 0) | none
  if initial.net.nodes.lookup parent == some .lam then
    guard (slot == 1)
    return ⟨f,← locations.lookup (.lambda parent),← originalLambda f.positiveId older,false⟩
  guard (initial.net.nodes.lookup parent == some .dupNeg)
  let (prev,pastBirth,oldSlot) ← copyBirth f.positiveId older
  guard (prev.negativeId == parent && oldSlot == slot && originalFork parent pastBirth)
  let .port binder 1 ← Readback.mate initial.net (.port parent 0) | none
  let owner ← locations.lookup (.lambda binder)
  let leavesAt := ThreeUseBindings.leaves source locations owner initial.net (initial.net.nodes.length+1)
  let uses ← leavesAt (.port parent slot)
  let left ← leavesAt (.port req 1)
  let right ← leavesAt (.port req 2)
  guard (uses == left ++ right)
  return ⟨f,owner,← originalLambda prev.positiveId pastBirth,true⟩

/-- Select the two cuts by following the original application's function
    and its lambda binder, then the right child of that binder tree. -/
private def sourceFork (child : Bool) : Option Nat := do
  let .port app 0 ← Readback.mate initial.net (.port 0 0) | none
  let .port binder 0 ← Readback.mate initial.net (.port app 2) | none
  let .port upper 0 ← Readback.mate initial.net (.port binder 1) | none
  if child then
    let .port lower 0 ← Readback.mate initial.net (.port upper 2) | none
    return lower
  return upper

/-- A positive recognition is specific to the outer source beta and its two
    actual compiler forks. The guard uses source addresses and the physical
    producer's principal layout; it does not query its auxiliary readings. -/
private def recognized (past : List Frame) (p n : Nat) :
    Option {e : OriginEvent // e.owner = [.fn] ∧ e.object = [.arg] ∧
      sourceFork e.refined = some e.birth.negativeId ∧ RepeatedRecognition.atBirth e.birth p n} := do
  let e ← event past p n
  if h : e.owner = [.fn] ∧ e.object = [.arg] ∧ sourceFork e.refined = some e.birth.negativeId ∧
      RepeatedRecognition.atBirth e.birth p n then return ⟨e,h⟩
  else none

def classifyEncounter (past : List Frame) (p n : Nat) : Option Bool :=
  (recognized past p n).map (fun e => e.val.refined)

/-- Both fronts still descend from the two sockets of one LAM spread.
    This also applies to the spread of a previously produced lambda. -/
theorem classified_birth (hit : classifyEncounter past p n = some child) :
    (pairBirth p n past).isSome := by
  obtain ⟨e,found,_⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨ev,atEvent,_⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨birth,atBirth,_⟩ := Option.bind_eq_some_iff.mp atEvent
  exact Option.isSome_iff_exists.mpr ⟨_,atBirth⟩

private def routes (object owner : Addr) (req rel slot : Nat) : Option Origin := do
  let rhs ← nativeRhs false .lam .dupNeg
  let .pin aux ← Readback.mate rhs (.port rel 0) | none
  let side ← match aux with
    | 0 => some LamSide.binder
    | 1 => some LamSide.body
    | _ => none
  let .port copy k ← Readback.mate rhs (.port rel slot) | none
  guard (rhs.nodes.lookup copy == some .lam && k == aux+1)
  let .pin pin ← Readback.mate rhs (.port copy 0) | none
  guard (pin == 2 || pin == 3)
  let uses ← ThreeUseBindings.leaves source locations owner initial.net (initial.net.nodes.length+1)
    (.port req (pin-1))
  return ⟨object,side,uses⟩

def encounterOrigins (past : List Frame) (p n : Nat) (i j : Bool) : Option (Origin × Origin) := do
  let e ← recognized past p n
  return (← routes e.val.object e.val.owner e.val.birth.negativeId (p-e.val.birth.before.nextId) (Trace.slot i),
    ← routes e.val.object e.val.owner e.val.birth.negativeId (n-e.val.birth.before.nextId) (Trace.slot j))

/-- Proof-side observer, valid for this source and arbitrary presented histories.
    Failure to recover the producer, its request, or its ordered routes is explicit. -/
def readEncounterWindow (window : Option Development.Marked) (past : List Frame) (p n : Nat) (i j : Bool) :
    Option (List SourceWindowBinding.Wire) := do
  let (left,right) ← encounterOrigins past p n i j
  ThreeUseBindings.groupRead source (← window) left right

def readAtEncounter := readEncounterWindow ThreeUseBindings.contractum

def branchUses (child arm : Bool) : List Use :=
  if child then [if arm then use₂ else use₁]
  else if arm then [use₁,use₂] else [ThreeUseBindings.use₀]

/-- Every successful producer recognition determines all four actual
    auxiliary roles and groups. The history and allocation base are arbitrary. -/
theorem origins_classified (hit : classifyEncounter past p n = some child) (i j : Bool) :
    encounterOrigins past p n i j = some
      (⟨[.arg],.binder,branchUses child i⟩,⟨[.arg],.body,branchUses child j⟩) := by
  obtain ⟨e,found,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨owner,obj,req,born⟩ := e.property
  obtain ⟨_,_,pos,neg⟩ := RepeatedRecognition.atBirth_layout.mp born
  have q : e.val.birth.negativeId = if child then 6 else 5 := by
    change e.val.refined = child at eq
    rw [eq] at req
    cases child <;> exact (Option.some.inj req).symm
  unfold encounterOrigins
  rw [found]
  change (do
    let left ← routes _ _ _ (p-e.val.birth.before.nextId) (Trace.slot i)
    let right ← routes _ _ _ (n-e.val.birth.before.nextId) (Trace.slot j)
    return (left,right)) = _
  have rp : p-e.val.birth.before.nextId = 2 := by omega
  have rn : n-e.val.birth.before.nextId = 3 := by omega
  rw [rp,rn,owner,obj,q]
  cases child <;> cases i <;> cases j <;> decide +kernel

theorem reads_classified (hit : classifyEncounter past p n = some child) :
    readAtEncounter past p n = if child then lower_table else ThreeUseBindings.table := by
  funext i j
  rw [readAtEncounter,readEncounterWindow,origins_classified hit]
  cases child <;> cases i <;> cases j <;> decide +kernel

theorem selected_classified (hit : classifyEncounter past p n = some child) :
    BindingChoice.select (readAtEncounter past p n) = some true := by
  rw [reads_classified hit]
  cases child
  · exact ThreeUseBindings.selects_ann
  · exact lower_selects_ann

/-- Align two independently scheduled physical prefixes at their producers.
    Their source observations may use unrelated legal suffixes after the
    first beta. No equality of the physical or lexical tables is assumed. -/
theorem same_encounter_reads (left : classifyEncounter past p n = some cut)
    (right : classifyEncounter past' p' n' = some cut)
    (nonempty : moves ≠ []) (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some last)
    (nonempty' : moves' ≠ []) (legal' : FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves' = some last') :
    readEncounterWindow (savedFirst moves) past p n = readEncounterWindow (savedFirst moves') past' p' n' := by
  rw [savedFirst_eq moves nonempty legal,savedFirst_eq moves' nonempty' legal']
  exact (reads_classified left).trans (reads_classified right).symm

theorem classify_concrete :
    classifyEncounter delayed.past 12 13 = some false ∧
    classifyEncounter lowerState.past 20 21 = some true := by decide +kernel

theorem reads_concrete :
    readAtEncounter delayed.past 12 13 = ThreeUseBindings.table ∧
    readAtEncounter lowerState.past 20 21 = lower_table := by
  constructor <;> funext i j <;> cases i <;> cases j <;> decide +kernel

end S8S10.PortOrigin.ThreeUseResidualBindings
