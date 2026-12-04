import S8S10.ThreeUseLocalDomain
import S8S10.LocalRequestReflection
import S8S10.GroupedSourceBinding
import S8S10.BinderCutKeys

namespace S8S10.PortOrigin.ThreeUseBindings

open ThreeUseLocalDomain (source initial meeting)
open Source (Addr)

structure Use where
  socket : Endpoint
  path : Addr
  deriving DecidableEq, Repr

/-- Interpret a fork output by following actual wires. A syntax socket is
    accepted only when its variable is lexically bound by this source lambda. -/
def leaves (term : Term) (locations : List (Location × Addr)) (owner : Addr) (net : Net Tag) :
    Nat → Endpoint → Option (List Use)
  | 0, _ => none
  | fuel+1, out => do
    let sink ← Readback.mate net out
    match sink with
    | .port child 0 =>
      if net.nodes.lookup child == some .dupNeg then
        return (← leaves term locations owner net fuel (.port child 1)) ++
          (← leaves term locations owner net fuel (.port child 2))
    | _ => pure ()
    let path ← locations.lookup (.variable sink)
    guard (Source.binderAt term path == some owner)
    return [⟨sink,path⟩]

private def inputNet := LocalRequestReflection.erase initial
private def live := LocalRequestReflection.erase meeting
private def locations := syntaxLocations inputNet [] (.port 0 0) source

/-- Recover the owner from the binder wire at the upper fork's principal. -/
def owner (req : Nat) : Option Addr := do
  let .port lam 1 ← Readback.mate inputNet (.port req 0) | none
  locations.lookup (.lambda lam)

def group (req slot : Nat) : Option (List Use) := do
  guard (inputNet.nodes.lookup req == some .dupNeg)
  leaves source locations (← owner req) inputNet (inputNet.nodes.length+1) (.port req slot)

def use₀ : Use := ⟨.port 4 2,[.fn,.body,.fn,.fn]⟩
def use₁ : Use := ⟨.port 4 1,[.fn,.body,.fn,.arg]⟩
def use₂ : Use := ⟨.port 3 1,[.fn,.body,.arg]⟩

theorem upper_groups : owner 5 = some [.fn] ∧
    group 5 1 = some [use₀] ∧ group 5 2 = some [use₁,use₂] := by decide +kernel

/-- The two missing initial records belong to different cuts of the same
    binder. Their static names contain source paths only. -/
theorem initial_cuts :
    Compiler.CompiledForks.cutLabel allLAPP source 5 = some ([.fn],use₁.path) ∧
    Compiler.CompiledForks.cutLabel allLAPP source 6 = some ([.fn],use₂.path) ∧
    use₁.path ≠ use₂.path := by decide +kernel

private def start : RefState := ⟨inputNet,[]⟩
private def before := Trace.runScript start [⟨1,0,.lapp,.nfrcNeg⟩,⟨2,8,.lam,.app⟩]
private def spread : Trace.Move := ⟨7,5,.lam,.dupNeg⟩
private def last := spread.fire before

/-- The states used to interpret the birth are the actual native erasures
    at the third firing. The prefix uses no oracle-dependent step. -/
theorem birth (o : Oracle) : Schedule.Steps (RefStep o) 3 start last ∧ last.net = live := by
  exact ⟨Trace.script_reachable o start
    [⟨1,0,.lapp,.nfrcNeg⟩,⟨2,8,.lam,.app⟩,spread] (by decide +kernel),by decide +kernel⟩

structure Origin where
  object : Addr
  side : LamSide
  group : List Use
  deriving DecidableEq, Repr

/-- First follow the local LAM-copy RHS from the newborn front through the
    copy to its request pin. Check both wires again on the materialized net
    and follow that copy's principal to its live syntax sinks. -/
def front (id slot : Nat) : Option Origin := do
  let rhs ← nativeRhs false spread.a spread.b
  let base := before.net.nextId
  guard (base ≤ id)
  let relative := id - base
  let .pin aux ← Readback.mate rhs (.port relative 0) | none
  let side ← match aux with
    | 0 => some LamSide.binder
    | 1 => some LamSide.body
    | _ => none
  let .port copy k ← Readback.mate rhs (.port relative slot) | none
  guard (rhs.nodes.lookup copy == some .lam && k == aux+1)
  let .pin pin ← Readback.mate rhs (.port copy 0) | none
  guard (pin == 2 || pin == 3)
  let requestSlot := pin-1
  guard (live.nodes.lookup (base+copy) == some .lam &&
    Readback.mate live (.port id slot) == some (.port (base+copy) k))
  let origSink ← Readback.mate inputNet (.port spread.j requestSlot)
  guard (Readback.mate live (.port (base+copy) 0) == some origSink)
  let uses ← group spread.j requestSlot
  let liveUses ← leaves source locations (← owner spread.j) live (live.nodes.length+1) (.port (base+copy) 0)
  guard (uses == liveUses)
  return ⟨← locations.lookup (.lambda spread.i),side,uses⟩

theorem four_origins (b : Bool) :
    let uses := if b then [use₁,use₂] else [use₀]
    front 12 (Trace.slot b) = some ⟨[.arg],.binder,uses⟩ ∧
    front 13 (Trace.slot b) = some ⟨[.arg],.body,uses⟩ := by
  cases b <;> decide +kernel

private def Origin.ports (o : Origin) : List Lineage.Port :=
  o.group.map fun x => ⟨⟨o.object,[]⟩,o.side,⟨x.path,[]⟩⟩

/-- Retain all lexical witnesses, including multiple uses on one branch. -/
def groupRead (t : Term) (u : Development.Marked) (p n : Origin) : Option (List SourceWindowBinding.Wire) :=
  SourceWindowBinding.readGroups t [u] p.ports n.ports

def contractum := FiniteSourceHistory.step (Development.run source []) []

theorem source_step : ∃ u, contractum = some u ∧ source.Beta u.erase := by
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (show contractum.isSome = true by decide)
  exact ⟨u,hu,FiniteSourceHistory.step_beta hu⟩

def table (i j : Bool) : Option (List SourceWindowBinding.Wire) := do
  groupRead source (← contractum) (← front 12 (Trace.slot i)) (← front 13 (Trace.slot j))

def wire (copy : Addr) : SourceWindowBinding.Wire := ⟨⟨[.fn,.body],[]⟩,copy ++ [.body],copy⟩

/-- In (I I) I the three copies have different de Bruijn binders. The
    right/right observation contains both bindings even though there is
    only one physical right-hand lambda at the meeting. -/
theorem cells :
    table false false = some [wire [.fn,.fn]] ∧ table false true = some [] ∧
    table true false = some [] ∧ table true true = some [wire [.fn,.arg],wire [.arg]] ∧
    wire [.fn,.arg] ≠ wire [.arg] := by
  decide +kernel

/-- Every reported wire is a de Bruijn binding in the actual contractum
    observed after this source beta, including both members of the right group. -/
theorem lexical {u ws w} (step : contractum = some u) (i j : Bool)
    (observed : table i j = some ws) (member : w ∈ ws) :
    Source.binderAt u.erase w.occurrence = some w.binder := by
  unfold table at observed
  obtain ⟨part,h,ok⟩ := Option.bind_eq_some_iff.mp observed
  cases Option.some.inj (step.symm.trans h)
  obtain ⟨p,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨n,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,mem,bound,_⟩ := SourceWindowBinding.group_lexical
    (show SourceWindowBinding.readGroups source [u] p.ports n.ports = some ws from ok) member
  exact List.mem_singleton.mp mem ▸ bound

theorem selects_ann : BindingChoice.select table = some true := by
  obtain ⟨ll,lr,rl,rr,_⟩ := cells
  apply BindingChoice.select_by_occupancy
  · intro i j
    cases i <;> cases j <;> simp [ll,lr,rl,rr]
  · intro i j
    cases i <;> cases j <;> simp [BindingChoice.binding,ll,lr,rl,rr,Patch.supports_ann]

end S8S10.PortOrigin.ThreeUseBindings
