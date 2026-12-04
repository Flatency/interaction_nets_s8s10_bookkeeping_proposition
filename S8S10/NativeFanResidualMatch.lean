import S8S10.NativeFanDynamicEncounters
import S8S10.NativeClassicalPaths
import S8S10.IdentityNativeMeeting
import Lamping.Lamping.PathSiteTransport
import Lamping.Lamping.InitialPathProjection
import Lamping.Lamping.GraphBalancePreservation

namespace S8S10.PortOrigin.NativeFanResidualMatch

open Lamping AG Graph
open NativeFanDynamicResiduals (SiteMap Birth)

inductive Grid where
  | commPos | commNeg | lam | app
  deriving DecidableEq, Repr

inductive Copy where
  | passive (branch : Bool)
  | active (branch : Bool)
  deriving DecidableEq, Repr

def Grid.op : Grid → Op
  | .lam => .lam
  | .app => .app
  | _ => .fan

def Grid.rule : Grid → ClassicalNativeWires.Rule
  | .commPos => .commPositive
  | .commNeg => .commNegative
  | .lam => .copyLam
  | .app => .copyApp

def Grid.aux : (c : Grid) → Bool → Aux c.op
  | .commPos, a | .commNeg, a | .lam, a | .app, a => a

def Grid.schema (c : Grid) (i j : Nat) (lt : i < j) := Schema.fanAction c.op i j lt
def Grid.action (c : Grid) := actionOf c.rule.tags.1 c.rule.tags.2 false
def Copy.birth : Copy → Birth
  | .passive b => .fanPassive b
  | .active a => .fanActive a

def Grid.slot : Grid → Copy → Nat
  | .commNeg, .passive b => 2 + b.toNat
  | .commNeg, .active a => a.toNat
  | .app, .active a => 2 + (!a).toNat
  | _, .passive b => b.toNat
  | _, .active a => 2 + a.toNat

def Grid.old (c : Grid) (f : Frame) : Copy → Nat
  | .passive _ => if c.rule.positiveActive then f.negativeId else f.positiveId
  | .active _ => if c.rule.positiveActive then f.positiveId else f.negativeId

def Grid.newborn (c : Grid) (f : Frame) (k : Copy) := f.before.nextId + c.slot k
def Grid.passiveSlot (c : Grid) (a : Bool) := ClassicalNativeWires.slot c.op (.inr (c.aux a))
def Grid.frontSlot (_c : Grid) (b : Bool) := ClassicalNativeWires.slot .fan (.inr b)

def Grid.rawTag : Grid → Copy → Tag
  | .commPos, .passive _ | .commNeg, .active _ => .dupNeg
  | .commPos, .active _ | .commNeg, .passive _ => .dupPos
  | .lam, .passive _ => .lam
  | .lam, .active a => if a then .dupNeg else .dupPos
  | .app, .passive _ => .app
  | .app, .active a => if a then .dupNeg else .dupPos

private theorem action_spec (c : Grid) (choice : Bool) (pos neg : Tag)
    (atGrid : actionOf pos neg choice = c.action) :
    pos = c.rule.tags.1 ∧ neg = c.rule.tags.2 ∧
      nativeRhs choice pos neg = some (NativeClassicalPaths.rhs c.rule) := by
  have a := congrArg Action.positive atGrid
  have b := congrArg Action.negative atGrid
  change pos = c.rule.tags.1 at a
  change neg = c.rule.tags.2 at b
  subst pos
  subst neg
  cases c <;> cases choice <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction

private theorem raw_node (c : Grid) (k : Copy) : (c.slot k,c.rawTag k) ∈ (NativeClassicalPaths.rhs c.rule).nodes := by
  cases c <;> cases k with | active a | passive a => cases a <;> decide

private theorem raw_grid (c : Grid) (b a : Bool) : (NativeClassicalPaths.rhs c.rule).HasWire
    (.port (c.slot (.passive b)) (c.passiveSlot a)) (.port (c.slot (.active a)) (c.frontSlot b)) := by
  cases c <;> cases a <;> cases b <;> decide

/-- The actual contraction in its surrounding native graph allocates
these four tagged nodes and these four internal wires. -/
theorem native_children (fire : RefFire o r f u) (c : Grid) (atGrid : f.action = c.action) :
    (∀ k, (c.newborn f k,c.rawTag k) ∈ u.net.nodes) ∧
    ∀ b a, u.net.HasWire (.port (c.newborn f (.passive b)) (c.passiveSlot a))
      (.port (c.newborn f (.active a)) (c.frontSlot b)) := by
  cases fire with
  | @fire pn nn pos neg rhs enabled patch =>
    obtain ⟨_,_,rhsEq⟩ := action_spec c (o r pn nn) pos neg atGrid
    cases Option.some.inj (patch.symm.trans rhsEq)
    exact ⟨fun k => List.mem_append_right _ (List.mem_map.mpr ⟨(c.slot k,c.rawTag k),raw_node c k,rfl⟩),
      fun b a => contract_internal_wire _ _ _ _ _ _ (raw_grid c b a)⟩

section Physical

variable {B : Type} [FiniteNames B] {g h : ActualNet B} {s : Schema}

def rhsNode (p : SiteMap s g h) (v : s.right.N) : h.Node := by
  cases p with | atSite k site before after => exact after.nodes (.inr v)

def rhsEnd (p : SiteMap s g h) (e : AG.Endpoint s.right.net) : AG.Endpoint h.net := by
  cases p with
  | @atSite K W V _ _ _ k site before after =>
    exact after.ends (AG.plugRight (cutFragment site.net (pathPartition s V) site.closed) s.right.net e)

theorem rhs_wire (p : SiteMap s g h) (e : AG.Endpoint s.right.net) :
    h.net.wire (rhsEnd p e) = rhsEnd p (s.right.net.wire e) := by
  cases p with
  | @atSite K W V _ _ _ k site before after =>
    let c := cutFragment site.net (pathPartition s V) site.closed
    exact (after.wiring _).symm.trans (congrArg after.ends (plugRight_wire c s.right.net e))

theorem rhs_labels (p : SiteMap s g h) (v : s.right.N) : h.net.label (rhsNode p v) = s.right.net.label v := by
  cases p with | atSite k site before after => exact after.labels (.inr v)

theorem rhs_node_injective (p : SiteMap s g h) : Function.Injective (rhsNode p) := by
  cases p with | atSite k site before after => exact fun _ _ e => Sum.inr.inj (after.nodes.injective e)

theorem rhs_labelling (p : SiteMap s g h) {es : List (AG.Endpoint s.right.net)} {a b : Context}
    (lab : Labelling s.right.net es a b) : Labelling h.net (es.map (rhsEnd p)) a b := by
  cases p with
  | @atSite K W V _ _ _ k site before after =>
    simpa only [List.map_map] using after.labelling (lab.plugRight (cutFragment site.net (pathPartition s V) site.closed))

theorem rhs_labelling_iff (p : SiteMap s g h) (es : List (AG.Endpoint s.right.net)) (a b : Context) :
    Labelling h.net (es.map (rhsEnd p)) a b ↔ Labelling s.right.net es a b := by
  refine ⟨?_,rhs_labelling p⟩
  intro lab
  cases p with
  | @atSite K W V _ _ _ k site before after =>
    let cut := cutFragment site.net (pathPartition s V) site.closed
    have eq : (es.map (rhsEnd (SiteMap.atSite k site before after))).map after.symm.ends =
        es.map (AG.plugRight cut s.right.net) := by
      rw [List.map_map]
      exact List.map_congr_left fun e _ => after.ends.left_inv _
    exact (eq ▸ after.symm.labelling lab).plugRight_reflect cut _

variable {c : Grid} {i j : Nat} {lt : i < j}

def Grid.rhsId (c : Grid) {i j : Nat} {lt : i < j} : Copy → (c.schema i j lt).right.N
  | .passive b => .inl b
  | .active a => .inr (c.aux a)

def child (p : SiteMap (c.schema i j lt) g h) (k : Copy) : h.Node := rhsNode p (c.rhsId k)

def parent (p : SiteMap (c.schema i j lt) g h) : Copy → g.Node
  | .passive _ => p.ends.2
  | .active _ => p.ends.1

theorem child_back (p : SiteMap (c.schema i j lt) g h) (k : Copy) :
    p.back (child p k) = (parent p k,k.birth) := by
  cases p with
  | atSite fixed site before after =>
    cases c <;> cases k <;> simp only [child,rhsNode,SiteMap.back,after.nodes.left_inv] <;> rfl

theorem child_injective (p : SiteMap (c.schema i j lt) g h) : Function.Injective (child p) := by
  intro a b eq
  have birth := congrArg (fun z => (p.back z).2) eq
  simp only [child_back] at birth
  cases a <;> cases b <;> simp_all [Copy.birth]

theorem child_label (p : SiteMap (c.schema i j lt) g h) (k : Copy) :
    h.net.label (child p k) = match k with | .passive _ => AG.label c.op j | .active _ => AG.label .fan i := by
  cases k <;> exact rhs_labels p _

def crossLeft (p : SiteMap (c.schema i j lt) g h) (b a : Bool) :=
  rhsEnd p (.inl ⟨.inl b,.inr (c.aux a)⟩)
def crossRight (p : SiteMap (c.schema i j lt) g h) (b a : Bool) :=
  rhsEnd p (.inl ⟨.inr (c.aux a),.inr b⟩)

/-- One native and one AG grid fire. No matching decision, level map,
four-port table, or after-state relation is an input to these equalities. -/
theorem two_grids (p : SiteMap (c.schema i j lt) g h) (fire : RefFire o r f u) (atGrid : f.action = c.action) :
    (∀ k, (c.newborn f k,c.rawTag k) ∈ u.net.nodes ∧ p.back (child p k) = (parent p k,k.birth)) ∧
    ∀ b a, u.net.HasWire (.port (c.newborn f (.passive b)) (c.passiveSlot a))
      (.port (c.newborn f (.active a)) (c.frontSlot b)) ∧
      h.net.wire (crossLeft p b a) = crossRight p b a ∧ h.net.wire (crossRight p b a) = crossLeft p b a := by
  obtain ⟨nodes,wires⟩ := native_children fire c atGrid
  exact ⟨fun k => ⟨nodes k,child_back p k⟩,fun b a => ⟨wires b a,rhs_wire p _,rhs_wire p _⟩⟩

def Grid.rawEnd (c : Grid) (i j : Nat) (lt : i < j) : AG.Endpoint (c.schema i j lt).right.net → Endpoint := by
  cases c with
  | commPos => exact ClassicalNativeWires.Rule.after .commPositive i j lt
  | commNeg => exact ClassicalNativeWires.Rule.after .commNegative i j lt
  | lam => exact ClassicalNativeWires.Rule.after .copyLam i j lt
  | app => exact ClassicalNativeWires.Rule.after .copyApp i j lt

/-- For these same actual child nodes every finite path internal to the
replaced fragment has the same contexts on the native RHS as in the
entire graph after the registered AG site fired. -/
theorem ambient_paths (p : SiteMap (c.schema i j lt) g h) (es : List (AG.Endpoint (c.schema i j lt).right.net))
    (a b : Context) :
    NativeClassicalPaths.Labelled (NativeClassicalPaths.rhs c.rule) (NativeClassicalPaths.afterLevel c.rule i j)
      (es.map (c.rawEnd i j lt)) a b ↔ Labelling h.net (es.map (rhsEnd p)) a b := by
  rw [rhs_labelling_iff]
  cases c with
  | commPos => exact (NativeClassicalPaths.paths_iff .commPositive i j lt a b).2 es
  | commNeg => exact (NativeClassicalPaths.paths_iff .commNegative i j lt a b).2 es
  | lam => exact (NativeClassicalPaths.paths_iff .copyLam i j lt a b).2 es
  | app => exact (NativeClassicalPaths.paths_iff .copyApp i j lt a b).2 es

end Physical
end S8S10.PortOrigin.NativeFanResidualMatch
