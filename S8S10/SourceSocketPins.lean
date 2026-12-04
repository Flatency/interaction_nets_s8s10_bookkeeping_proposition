import S8S10.CopyScopeFamilyReplay

namespace S8S10.PortOrigin.SourceSocketPins

open Source (Addr)
open Development (Mark Marked)
open CopyScopeHistory (Pins mark developed)
open SocketCausality (Tree)
open ProducerBindingTransport (Key)
open FiniteSourceHistory (initial run)

def mover : Tree → Option Addr
  | .input (.fork owner _) => some owner
  | .output a slot l r => do
    let (left,_,_) ← PropagatedSocket.frontLayout a slot
    if left then mover l else mover r
  | _ => none

/-- A single enclosing binder can describe the original subtree only
    when it owns every variable occurrence below the socket's focus. -/
def covers (t : Term) (arg : Addr) (focus : List Addr) : Bool :=
  (FiniteSourceHistory.addresses (initial t)).all fun v =>
    match Source.subtermAt t v with
    | some (.var _) => !(focus.any fun a => a.isPrefixOf v) || Source.binderAt t v == some arg
    | _ => true

theorem covers_owner (h : covers t arg focus = true)
    (mem : v ∈ FiniteSourceHistory.addresses (initial t)) (leaf : Source.subtermAt t v = some (.var n))
    (inside : a ∈ focus) (under : a.isPrefixOf v = true) : Source.binderAt t v = some arg := by
  have test := List.all_eq_true.mp h v mem
  have below : (focus.any fun x => x.isPrefixOf v) = true := List.any_eq_true.mpr ⟨a,inside,under⟩
  simpa [leaf,below] using test

/-- When both object sockets cover the same source subtree, enumerate its
    uses bound by the argument lambda. Copy uses come separately from
    the positive and negative branches. No equality of those uses is tested. -/
def fromSockets (t : Term) (caller : Addr) (p q r s : PropagatedSocket.Socket) : Option Pins := do
  let cut := caller.dropLast
  let arg := cut ++ [.arg]
  guard (caller == cut ++ [.fn])
  let .some (.lam _) := Source.subtermAt t arg | none
  guard (p.focus == q.focus && p.focus == r.focus && p.focus == s.focus)
  guard (!p.focus.isEmpty && (p.focus.all fun x => arg.isPrefixOf x && (Source.subtermAt t x).isSome) && covers t arg p.focus)
  let leaves := (Source.usesOf t arg).filter fun x => p.focus.any fun a => a.isPrefixOf x
  let col (uses : List Addr) := uses.flatMap fun u => leaves.map fun x => (mark u,mark x)
  return ⟨mark caller,mark arg,⟨p.uses.map mark,q.uses.map mark⟩,⟨col r.uses,col s.uses⟩⟩

def subtreePins (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let caller ← mover k.1
  guard (mover k.2 == some caller)
  fromSockets t caller (← SocketCausality.socket g k.1 false) (← SocketCausality.socket g k.1 true)
    (← SocketCausality.socket g k.2 false) (← SocketCausality.socket g k.2 true)

structure Request where
  caller : Mark
  uses : Branches (List Mark)

def request (t : Term) (g : Net Tag) (tree : Tree) : Option Request := do
  match tree with
  | .input _ =>
    let f ← SubdividedSourcePorts.original g tree
    return ⟨mark f.owner,⟨f.sides.first.map mark,f.sides.second.map mark⟩⟩
  | .output a slot x y =>
    guard (a == RecursiveCopyScope.comm)
    let (_,w) ← RecursiveCopyScope.locate t g x y
    let b ← SubdividedSourcePorts.copySide a slot true .dupNeg
    let [use] := w.rows.get b | none
    let transported (j : Bool) := do
      let side ← SubdividedSourcePorts.column slot b j
      return (w.columns.get side).map (SubdividedSourcePorts.inserted use)
    return ⟨SubdividedSourcePorts.inserted use w.object,⟨← transported false,← transported true⟩⟩

/-- A direct binder/body wire. A prior COMM can have copied the request
    for this lambda, so its two uses may themselves have nonempty histories. -/
private def identitySide (t : Term) (g : Net Tag) (k : Tree) (aux : Nat) : Option (Addr × Request) := do
  let .output a slot (.input (.lambda path)) req := k | none
  guard (a == RecursiveCopyScope.lamCopy && Source.subtermAt t path == some (.lam (.var 0)))
  let (id,.lam) ← SocketCausality.resolve g (.lambda path) | none
  guard (g.HasWire (.port id 1) (.port id 2))
  let (false,h,bs) ← PropagatedSocket.frontLayout a slot | none
  guard (h == aux)
  let f ← request t g req
  return (path,⟨f.caller,⟨f.uses.get bs.first,f.uses.get bs.second⟩⟩)

def identityPins (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  let (l,p) ← identitySide t g k.1 0
  let (r,n) ← identitySide t g k.2 1
  guard (l == r && p.caller == n.caller)
  let col (uses : List Mark) := uses.map fun m => (m,mark (r ++ [.body]))
  return ⟨p.caller,mark l,p.uses,⟨col n.uses.first,col n.uses.second⟩⟩

def pins (t : Term) (g : Net Tag) (k : Key) : Option Pins :=
  ((RecursiveCopyScope.locate t g k.1 k.2).map fun w => CopyScopeHistory.pins w.2)
    <|> subtreePins t g k <|> identityPins t g k

def reports : SourceReportSchedules.Reports := fun t g k xs out =>
  ∃ p, pins t g k = some p ∧ developed p t xs out

abbrev reader := SourceReportSchedules.reader reports

theorem unique (a : reports t g k xs out) (b : reports t g k ys other) : out = other := by
  obtain ⟨p,h,w⟩ := a
  obtain ⟨q,j,v⟩ := b
  cases Option.some.inj (h.symm.trans j)
  exact CopyScopeHistory.developed_unique w v

theorem consistent : SourceReportSchedules.Consistent reports := by
  rintro _ _ _ _ _ ⟨_,_,l,a⟩ ⟨_,_,h,b⟩
  cases unique l h
  exact Option.some.inj (a.symm.trans b)

theorem of_scope (old : CopyScopeHistory.reader t r i j xs out) : reader t r i j xs out := by
  obtain ⟨k,at_,d,w,loc,dev⟩ := old
  exact ⟨k,at_,_,by simp [pins,loc],dev⟩

/-- A proposed snapshot supplies positions only. The actual beta, both
    original marks, ownership and the positions of the copied variables
    are checked by inspect before this witness can be used. -/
def window (p : Pins) (s : Marked) (cut : Addr) := do
  let pos (m : Mark) := SourceMarkWords.address? s (SourceMarkWords.code m)
  let arg ← pos p.argBinder
  let caller ← pos p.funBinder
  guard (caller == (cut ++ [Branch.fn]) && (cut ++ [Branch.arg]).isPrefixOf arg)
  CopyScopeHistory.inspect p s cut (arg.drop (cut.length+1))
    (fun m => ((pos m).getD []).drop (cut.length+2))
    (fun x => ((pos x).getD []).drop (arg.length+1))

def check (t : Term) (p : Pins) (pre : List Addr) (cut : Addr) : Bool :=
  (run (initial t) pre).any fun s => (window p s cut).isSome

theorem witnessed (h : check t p pre cut = true) : developed p t (pre ++ [cut]) p.cells := by
  unfold check at h
  cases ran : run (initial t) pre with
  | none => simp [ran] at h
  | some s =>
    obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp (by simpa [ran] using h : (window p s cut).isSome = true)
    exact CopyScopeHistory.of_window w ran

abbrev Test := List Addr × Addr

/-- The finite list is a witness search only. The reader itself quantifies
    over all finite source exposures of the decoded pins. -/
def answer (t : Term) (tests : List Test) : SourcePrefixReplay.Lookup := fun r i j => do
  let k ← ProducerBindingTransport.key r i j
  let p ← pins t r.initialNet k
  let _ ← tests.find? fun test => check t p test.1 test.2
  BindingChoice.select p.cells

theorem justified (hit : answer t tests r i j = some d) : SourceTableSemantics.Justifies reader t r i j d := by
  obtain ⟨k,name,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,decoded,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨test,found,pick⟩ := Option.bind_eq_some_iff.mp hit
  have passed := List.find?_some (p := fun a : Test => check t p a.1 a.2) found
  exact ⟨_,_,⟨k,name,p,decoded,witnessed (pre := test.1) (cut := test.2) passed⟩,pick⟩

end S8S10.PortOrigin.SourceSocketPins
