import S8S10.CommResidualBinding

namespace S8S10.PortOrigin.CommForkWalk

open Source (Addr subtermAt)
open Development (Marked)
open GroupedRequestOrigins (Request)
open FrozenSocketOrigins (locate)
open ProducerBindingTransport (Key)
open SocketCausality (Tree Object resolve)
open FirstForkBinding (Event object)
open CommResidualPorts (out cell auxiliary)
open Compiler.CompiledForks (rootLookup)
open GroupedRequestMachine (rootRequest)

inductive Spine where
  | start (divider : Addr)
  | next (previous : Spine) (side : Bool) (divider : Addr)
  deriving Repr, DecidableEq

def Spine.divider : Spine → Addr
  | .start d | .next _ _ d => d

def neg (obj : Addr) (s : Spine) := Tree.input (.fork obj s.divider)
def pos (obj caller divider : Addr) : Spine → Tree
  | .start _ => .output (actionOf .lam .dupNeg false) 2 (.input (.lambda obj)) (.input (.fork caller divider))
  | .next prev side _ => out (pos obj caller divider prev) (neg obj prev) (2+side.toNat)

def key (obj caller divider : Addr) (s : Spine) : Key := (pos obj caller divider s, neg obj s)

private instance decWire (g : Net Tag) (a b : Endpoint) : Decidable (g.HasWire a b) := by unfold Net.HasWire; infer_instance

def node (g : Net Tag) (x : Object) (t : Tag) : Option Nat := do
  let (n,k) ← resolve g x
  guard (k == t)
  return n

private theorem resolved {id : Nat} (n : node g obj tag = some id) : resolve g obj = some (id,tag) := by
  obtain ⟨⟨k,t⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp n
  by_cases eq : t = tag
  · subst t; simp [guard] at rest; exact rest ▸ hit
  · simp [guard,eq] at rest; cases rest

/-- Only the input wire, producer slots and resolved lexical names are
    checked. In particular this test does not compare lists of source uses. -/
def joins (g : Net Tag) (from_ : Object) (tag : Tag) (port : Nat) (to_ : Object) : Bool :=
  ((node g from_ tag).bind fun a => (node g to_ .dupNeg).map (fun b =>
      decide (g.HasWire (.port a port) (.port b 0)))) == some true

theorem joins_spec (h : joins g from_ tag port to_ = true) :
    ∃ a b, resolve g from_ = some (a,tag) ∧ resolve g to_ = some (b,.dupNeg) ∧
      g.HasWire (.port a port) (.port b 0) := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp h)
  obtain ⟨b,hb,w⟩ := Option.map_eq_some_iff.mp rest
  exact ⟨a,b,resolved ha,resolved hb,of_decide_eq_true w⟩

def linked (g : Net Tag) (obj : Addr) : Spine → Bool
  | .start d => joins g (.lambda obj) .lam 1 (.fork obj d)
  | .next prev side d => linked g obj prev && joins g (.fork obj prev.divider) .dupNeg (1+side.toNat) (.fork obj d)

private theorem binder_output (lam : locate g l = some (.object (.node .lam h)))
    (arg : locate g r = some (.object (.splitter q))) :
    locate g (.output (actionOf .lam .dupNeg false) 2 l r) = some (.front (.node .lam h) 0 q) := by
  cases q with | mk owner cut uses =>
    cases uses; rw [locate,lam,arg]; rfl

/-- Decode the moving request through arbitrarily many earlier native
    crossings, and recover the *current* negative fork from its input node. -/
theorem decoded (input : Readback.graphInput? (graphOf g) = some t)
    (outer : locate g (.input (.fork caller divider)) = some (.object (.splitter q)))
    (valid : linked g obj s = true) :
    ∃ o r cid e, locate g (pos obj caller divider s) = some o ∧ o.request = some q ∧
      locate g (neg obj s) = some (.object (.splitter r)) ∧
      rootLookup (SourcePlacementRecovery.fromGraph g) t cid = some e ∧
      rootRequest (SourcePlacementRecovery.fromGraph g) t cid = some r ∧ e.owner = obj := by
  induction s with
  | start d =>
    obtain ⟨_,id,lam,fan,_⟩ := joins_spec valid
    obtain ⟨e,r,h,eq,req,rhs⟩ := FirstForkNative.request input fan
    have lhs : locate g (.input (.lambda obj)) = some (.object (.node .lam (.source obj))) := by rw [locate,lam]; rfl
    exact ⟨_,r,id,e,binder_output lhs outer,rfl,rhs,h,req,eq⟩
  | next prev side d ih =>
    obtain ⟨before,wire⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨o,r,_,_,hp,moving,hn,_⟩ := ih before
    obtain ⟨_,id,_,fan,_⟩ := joins_spec wire
    obtain ⟨e,z,h,eq,req,rhs⟩ := FirstForkNative.request input fan
    exact ⟨_,z,id,e,CommResidualPorts.positive hp moving hn side,rfl,rhs,h,req,eq⟩

end S8S10.PortOrigin.CommForkWalk
