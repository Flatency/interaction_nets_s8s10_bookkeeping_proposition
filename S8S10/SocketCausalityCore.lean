import S8S10.SourcePlacementRecovery
import S8S10.GroupedRequestMachine

/-! Causal names and extraction from actual recorded native frames.
This is the original SocketCausality reader, separated from socket interpretation
and example certificates. Its seed decoder is unchanged. Formerly private
helpers are protected so the compatibility module can reuse their definitions
without adding short names to downstream namespace opens. -/
namespace S8S10.PortOrigin.SocketCausality

open Source (Addr)
open GroupedRequestMachine (absoluteUses)

/-- Original syntax occurrences and binder-tree splits are named by
    addresses in the source term. The divider is the first right use. -/
inductive Object where
  | application (address : Addr)
  | lambda (address : Addr)
  | fork (owner divider : Addr)
  deriving Repr, DecidableEq

/-- Original syntax and fork splits have lexical names. Each subsequent
    vertex names an actual earlier interaction and its native output slot.
    The two parent positions are ordered by polarity. -/
inductive Tree where
  | input (source : Object)
  | output (action : Action) (slot : Nat) (positive negative : Tree)
  deriving Repr, DecidableEq

protected def source (g : Net Tag) := Readback.graphInput? (graphOf g)
open SocketCausality (source)

protected def fork (g : Net Tag) (id : Nat) :=
  (source g).bind fun t => Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.fromGraph g) t id

open SocketCausality (fork)

protected def leaf (g : Net Tag) (id : Nat) (tag : Tag) : Option Object := do
  let t ← source g
  let loc := syntaxLocations g [] (.port 0 0) t
  match tag with
  | .lam => (loc.lookup (.lambda id)).map Object.lambda
  | .app | .lapp => (loc.lookup (.application id)).map Object.application
  | .dupNeg => do
    let d ← fork g id
    return .fork d.owner (← (absoluteUses d true).head?)
  | _ => none

open SocketCausality (leaf)

def resolve (g : Net Tag) (name : Object) :=
  g.nodes.find? fun (id,tag) => leaf g id tag == some name

protected def rhs (a : Action) := nativeRhs (a.pairing.getD false) a.positive a.negative

open SocketCausality (rhs)

/-- A round trip at the compiled leaves makes a successful name sufficient
    to recover its actual seed on this input. No allocated handle occurs
    in the resulting tree. -/
def extract (g : Net Tag) : List Frame → Nat → Tag → Option Tree
  | [],id,tag => do
    let name ← leaf g id tag
    guard (resolve g name == some (id,tag))
    return .input name
  | f :: fs,id,tag =>
    if id < f.before.nextId then do
      guard (id != f.positiveId && id != f.negativeId)
      extract g fs id tag
    else do
      let slot := id - f.before.nextId
      let patch ← rhs f.action
      guard (patch.nodes.lookup slot == some tag)
      return .output f.action slot (← extract g fs f.positiveId f.action.positive)
        (← extract g fs f.negativeId f.action.negative)

def atNode (r : RefState) := extract r.initialNet r.past


end S8S10.PortOrigin.SocketCausality
