import S8S10.SocketCausality
import S8S10.SourceEventCells

namespace S8S10.PortOrigin.DynamicBinderPorts

open Development (Mark Marked)
open Source (Addr subtermAt)
open SocketCausality (Tree)
open FiniteSourceHistory (step addresses)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)

/-- A binary lexical fork with one use per side, in a particular dynamic
    copy of its binder. All three entries are source marks. -/
structure Fork where
  owner : Mark
  uses : Branches Mark
  deriving DecidableEq, Repr

def Fork.copy (use : Mark) (f : Fork) : Fork :=
  ⟨Lineage.inserted use f.owner,⟨Lineage.inserted use f.uses.first,Lineage.inserted use f.uses.second⟩⟩

inductive Label where
  | object (binder : Mark)
  | fork (ports : Fork)
  | moving (ports : Fork)
  | front (binder : Mark) (ports : Fork)
  deriving DecidableEq, Repr

def Label.negative (moving : Bool) (ports : Fork) : Label :=
  if moving then .moving ports else .fork ports

private def request : Label → Option Fork
  | .fork q | .moving q | .front _ q => some q
  | _ => none

/-- Interpret an earlier lambda spread or fan crossing by reading its
    actual patch. A copied fork inherits the substitution at every use
    as well as at the binder. No key comparison enters this fold. -/
def output (a : Action) (slot : Nat) (p n : Label) : Option Label := do
  guard ((a.positive == .lam || a.positive == .dupPos) && a.negative == .dupNeg)
  let left := a.positive == .dupPos
  let mov ← request (if left then p else n)
  let obj := if left then n else p
  let patch ← nativeRhs (a.pairing.getD false) a.positive a.negative
  match ← GroupedRequestOrigins.route patch left (if left then a.negative else a.positive) slot with
  | .copy b =>
    match obj with
    | .object m => return .object (Lineage.inserted (mov.uses.get b) m)
    | .fork f => return .fork (f.copy (mov.uses.get b))
    | .moving f => return .moving (f.copy (mov.uses.get b))
    | _ => none
  | .front aux bs =>
    let .object m := obj | none
    guard (a.positive == .lam)
    let ordered := {mov with uses := ⟨mov.uses.get bs.first,mov.uses.get bs.second⟩}
    if aux == 0 then return .front m ordered
    else if aux == 1 then return .moving ordered else none

/-- The object behind a frozen application does not contribute a copy
    choice to its two outgoing requests. Read the branch order from the
    native patch without requiring a label for that object. -/
def lappFront (slot : Nat) (n : Label) : Option Label := do
  let mov ← request n
  let patch ← nativeRhs false .lapp .dupNeg
  let .front _ bs ← GroupedRequestOrigins.route patch false .lapp slot | none
  return .moving {mov with uses := ⟨mov.uses.get bs.first,mov.uses.get bs.second⟩}

def decode (g : Net Tag) : Tree → Option Label
  | .input (.lambda p) => some (.object ⟨p,[]⟩)
  | .input (.fork owner divider) => do
    let tree := Tree.input (.fork owner divider)
    let [l] ← SocketCausality.groups g tree false | none
    let [r] ← SocketCausality.groups g tree true | none
    return .fork ⟨⟨owner,[]⟩,⟨⟨l,[]⟩,⟨r,[]⟩⟩⟩
  | .input _ => none
  | .output a i x y => do
    if a = actionOf .lapp .dupNeg false then lappFront i (← decode g y)
    else output a i (← decode g x) (← decode g y)

/-- Locate an actual bound variable by its complete copy history and
    test the de Bruijn index against the surrounding lambda. -/
def findUse (b : Marked) (m : Mark) := (addresses b).find? fun v =>
  markAt b v == some m && subtermAt b.erase v == some (.var (v.count .body))

theorem found_use (hit : findUse b m = some v) :
    markAt b v = some m ∧ subtermAt b.erase v = some (.var (v.count .body)) := by
  have ok := List.find?_some (p := fun v => markAt b v == some m &&
    subtermAt b.erase v == some (.var (v.count .body))) hit
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2⟩

structure Window (s : Marked) (cut owner : Addr) (target : Mark) (rows cols : Fork) where
  body : Marked
  arg : Marked
  inner : Marked
  appMark : Mark
  redex : subtree s cut = some (.app appMark (.lam rows.owner body) arg)
  binder : subtree arg owner = some (.lam cols.owner inner)
  anchor : target = cols.owner

def expose (s : Marked) (cut owner : Addr) (target : Mark) (rows cols : Fork) :
    Option (Window s cut owner target rows cols) :=
  match h : subtree s cut with
  | some (.app appMark (.lam lm b) arg) =>
    match a : subtree arg owner with
    | some (.lam im ib) =>
      if ok : lm = rows.owner ∧ im = cols.owner ∧ target = cols.owner then
        some ⟨b,arg,ib,appMark,ok.1 ▸ h,ok.2.1 ▸ a,ok.2.2⟩
      else none
    | _ => none
  | _ => none

def Window.cell (w : Window s cut owner target rows cols) (u : Marked) (i j : Bool) := do
  let v ← findUse w.body (rows.uses.get i)
  let x ← findUse w.inner (cols.uses.get j)
  SourceEventCells.nestedProbe u cut owner (fun _ => [v]) (fun _ => [x]) i j

theorem Window.bound (w : Window s cut owner target rows cols) (fire : step s cut = some u)
    (row : findUse w.body (rows.uses.get i) = some v) (col : findUse w.inner (cols.uses.get j) = some x) :
    Source.binderAt u.erase ((cut ++ (v ++ owner)) ++ .body :: x) = some (cut ++ (v ++ owner)) ∧
    w.cell u i j = some [(v,x)] := by
  have owns : CopiedSourceBinder.Owns w.arg.erase owner x :=
    ⟨_,by rw [CompiledIdentityWindows.erased_subtree,w.binder]; rfl,(found_use col).2⟩
  have lex := (SourceEventCells.lexical fire w.redex owns (found_use row).2 (found_use row).2).mpr rfl
  exact ⟨lex,by simpa [Window.cell,row,col,SourceEventCells.nestedProbe,SourceEventCells.pairs,List.append_assoc] using lex⟩

theorem under (h : subtree s p = some b) (q : Addr) :
    markAt s (p ++ q) = markAt b q := by
  induction p generalizing s with
  | nil => obtain rfl : s = b := by simpa [subtree] using h
           rfl
  | cons dir p ih => cases s <;> cases dir <;> first | exact ih h | cases h

/-- The marks of the variable and binder at the actual post-step addresses.
    These expressions depend only on the decoded auxiliary sockets: moving
    this event in the source may change either address without changing them. -/
theorem Window.marks (w : Window s cut owner target rows cols) (fire : step s cut = some u)
    (row : findUse w.body (rows.uses.get i) = some v) (col : findUse w.inner (cols.uses.get j) = some x) :
    markAt u (cut ++ (v ++ (owner ++ .body :: x))) = some (Lineage.inserted (rows.uses.get i) (cols.uses.get j)) ∧
    markAt u (cut ++ (v ++ owner)) = some (Lineage.inserted (rows.uses.get i) target) := by
  have owns : CopiedSourceBinder.Owns w.arg.erase owner x :=
    ⟨_,by rw [CompiledIdentityWindows.erased_subtree,w.binder]; rfl,(found_use col).2⟩
  have obj := (under w.binder (.body :: x)).trans (found_use col).1
  have lam : markAt w.arg owner = some cols.owner := by simpa using under w.binder []
  have rr := found_use row
  simpa only [w.anchor] using (CopiedSourceBinder.event fire w.redex owns rr.2 rr.2 rr.1 rr.1 obj lam).2

theorem Window.select_of_total (w : Window s cut owner target rows cols) (fire : step s cut = some u)
    (total : ∀ i j, (w.cell u i j).isSome = true) : BindingChoice.select (w.cell u) = some false := by
  apply BindingChoice.select_by_occupancy false total
  intro i j
  obtain ⟨ws,read⟩ := Option.isSome_iff_exists.mp (total i j)
  obtain ⟨_,row,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,col,_⟩ := Option.bind_eq_some_iff.mp rest
  simp [BindingChoice.binding,(w.bound fire row col).2,Patch.supports_comm]

def observe (g : Net Tag) (s : Marked) (cut owner : Addr) (pos neg : Tree) (i j : Bool) := do
  let .front target rows ← decode g pos | none
  let .fork cols ← decode g neg | none
  let w ← expose s cut owner target rows cols
  w.cell (← step s cut) i j

/-- A defined four-port observation on any marked source redex in this
    fragment determines COMM. No algorithm label or candidate bit is used. -/
theorem select_of_total (total : ∀ i j, (observe g s cut owner pos neg i j).isSome = true) :
    BindingChoice.select (observe g s cut owner pos neg) = some false := by
  obtain ⟨ws,seen⟩ := Option.isSome_iff_exists.mp (total false false)
  unfold observe at seen
  obtain ⟨a,pa,more⟩ := Option.bind_eq_some_iff.mp seen
  cases a with
  | front target rows =>
    obtain ⟨n,na,more⟩ := Option.bind_eq_some_iff.mp more
    cases n with
    | fork cols =>
      obtain ⟨w,window,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨u,fire,_⟩ := Option.bind_eq_some_iff.mp more
      have same : observe g s cut owner pos neg = w.cell u := by funext i j; simp [observe,pa,na,window,fire]
      exact same ▸ w.select_of_total fire (same ▸ total)
    | _ => contradiction
  | _ => contradiction

end S8S10.PortOrigin.DynamicBinderPorts
