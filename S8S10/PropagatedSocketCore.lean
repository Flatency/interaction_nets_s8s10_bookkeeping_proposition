import S8S10.GroupedRequestOrigins
import S8S10.SourcePlacementRecovery
import S8S10.SourceEventOrigins

namespace S8S10.PortOrigin.PropagatedSocket

open Source (Addr)
open Compiler.CompiledForks (Origin)
open GroupedRequestMachine (absoluteUses)
open GroupedRequestOrigins (route)
open Development (Marked)

/-- A focus is a set of original syntax occurrences. The other coordinate
    lists the original uses whose substitution copied those occurrences. -/
structure Socket where
  focus : List Addr
  uses : List Addr
  deriving Repr, DecidableEq

def untouched (past : List Frame) (id : Nat) :=
  past.all fun f => f.positiveId != id && f.negativeId != id

/-- Interpret the object auxiliary to which the newborn principal is wired.
    The original application's return is its syntax root. Its operand and
    the original lambda's body are their respective child occurrences. -/
def focus (syntaxAt : Location → Option Addr) (fork : Nat → Option Origin)
    (past : List Frame) (id : Nat) (obj : Tag) (aux : Nat) : Option (List Addr) := do
  guard (untouched past id)
  match obj,aux with
  | .app,0 | .lapp,0 => return [(← syntaxAt (.application id)) ++ [.arg]]
  | .lapp,1 => return [(← syntaxAt (.application id)) ++ [.fn]]
  | .app,1 => return [← syntaxAt (.application id)]
  | .lam,1 => return [(← syntaxAt (.lambda id)) ++ [.body]]
  | .dupNeg,0 => return absoluteUses (← fork id) false
  | .dupNeg,1 => return absoluteUses (← fork id) true
  | _,_ => none

structure Birth where
  moving : Nat
  movingTag : Tag
  object : Nat
  objectTag : Tag
  aux : Nat
  branch : Bool

/-- Read both the object auxiliary and the inherited branch from the actual
    RHS. A COMM already in the past supplies its patch to this decoder. -/
def frontLayout (action : Action) (slot : Nat) : Option (Bool × Nat × Branches Bool) := do
  let a := action.positive
  let n := action.negative
  let left := a == .dupPos
  guard (left || n == .dupNeg)
  let rhs ← nativeRhs (action.pairing.getD false) a n
  let .front aux branches ← route rhs left (if left then n else a) slot | none
  return (left,aux,branches)

def birth (f : Frame) (id : Nat) (tag : Tag) (b : Bool) : Option Birth := do
  let a := f.action.positive
  let n := f.action.negative
  let rhs ← nativeRhs (f.action.pairing.getD false) a n
  let slot := id - f.before.nextId
  guard (rhs.nodes.lookup slot == some tag)
  let (left,aux,branches) ← frontLayout f.action slot
  return ⟨if left then f.positiveId else f.negativeId, if left then a else n,
    if left then f.negativeId else f.positiveId, if left then n else a, aux, branches.get b⟩

/-- Follow the copying coordinate independently of the object coordinate.
    Several propagations can precede the original compiler fork. -/
def copies (fork : Nat → Option Origin) : List Frame → Nat → Tag → Bool → Option (List Addr)
  | [],id,tag,b => do
    guard (tag == .dupNeg)
    return absoluteUses (← fork id) b
  | f :: fs,id,tag,b =>
    if id < f.before.nextId then do
      guard (id != f.positiveId && id != f.negativeId)
      copies fork fs id tag b
    else do
      let atBirth ← birth f id tag b
      copies fork fs atBirth.moving atBirth.movingTag atBirth.branch

def history (syntaxAt : Location → Option Addr) (fork : Nat → Option Origin) :
    List Frame → Nat → Tag → Bool → Option Socket
  | [],_,_,_ => none
  | f :: fs,id,tag,b =>
    if id < f.before.nextId then do
      guard (id != f.positiveId && id != f.negativeId)
      history syntaxAt fork fs id tag b
    else do
      let h ← birth f id tag b
      return ⟨← focus syntaxAt fork fs h.object h.objectTag h.aux,
        ← copies fork fs h.moving h.movingTag h.branch⟩

def socket (r : RefState) (id : Nat) (tag : Tag) (b : Bool) : Option Socket := do
  let t ← r.source?
  let loc := syntaxLocations r.initialNet [] (.port 0 0) t
  history (fun key => loc.lookup key) (SourcePlacementRecovery.fork? r) r.past id tag b

abbrev Wire := Addr × Addr

private def hasParents (s : Socket) : Option (List Addr) → Bool
  | some [use,obj] => s.uses.contains use && s.focus.contains obj
  | _ => false

private theorem hasParents_iff : hasParents s parents = true ↔
    ∃ use ∈ s.uses, ∃ obj ∈ s.focus, parents = some [use,obj] := by
  constructor
  · intro h
    unfold hasParents at h
    split at h <;> try contradiction
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,List.contains_iff_mem.mp a,_,List.contains_iff_mem.mp b,rfl⟩
  · rintro ⟨_,hu,_,ho,rfl⟩
    simp [hasParents,hu,ho]

/-- Decode a source residual by its two parents in one marked beta step,
    then collect the lexical wires whose variable belongs to that subtree. -/
def wires (before after_ : Marked) (s : Socket) : List Wire := Id.run do
  let nodes := FiniteSourceHistory.addresses after_
  let roots := nodes.filter fun root => hasParents s (SourceEventOrigins.read before after_ root)
  return nodes.filterMap fun var => do
    guard (roots.any (fun root => root.isPrefixOf var))
    return (var,← Source.binderAt after_.erase var)

/-- Every reported wire is a lexical binding below a residual of the
    socket's own focus, copied by one of the socket's own source uses. -/
theorem mem_wires {s : Socket} :
    (v,l) ∈ wires before after_ s ↔
    Source.binderAt after_.erase v = some l ∧ v ∈ FiniteSourceHistory.addresses after_ ∧
    ∃ root ∈ FiniteSourceHistory.addresses after_, root.isPrefixOf v = true ∧
      ∃ use ∈ s.uses, ∃ obj ∈ s.focus, SourceEventOrigins.read before after_ root = some [use,obj] := by
  simp only [wires,Id.run,bind,pure,List.mem_filterMap]
  constructor
  · rintro ⟨v',hv,h⟩
    obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l',bound,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [guard,hasParents_iff] at guarded
    obtain ⟨root,present,use,hu,obj,ho,parents,below⟩ := guarded
    exact ⟨bound,hv,root,present,by simpa using below,use,hu,obj,ho,parents⟩
  · rintro ⟨bound,hv,root,present,below,use,hu,obj,ho,parents⟩
    refine ⟨v,hv,?_⟩
    simp [guard,bound,hasParents_iff]
    rw [if_pos ⟨root,present,⟨use,hu,obj,ho,parents⟩,by simpa using below⟩]
    rfl

def table (r : RefState) (before after_ : Marked) (p n : Nat) (i j : Bool) : Option (List Wire) := do
  let pos ← socket r p .dupPos i
  let neg ← socket r n .dupNeg j
  return (wires before after_ pos).filter (wires before after_ neg).contains


end S8S10.PortOrigin.PropagatedSocket
