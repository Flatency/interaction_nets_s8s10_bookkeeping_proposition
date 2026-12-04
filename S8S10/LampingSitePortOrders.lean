import S8S10.PortHistoryPermutation
import Lamping.Lambda.FiniteSelectionReindex

namespace S8S10.PortOrigin.LampingSitePortOrders

open Lamping
open Lambda (Path ParallelStep ParallelHistory PermEq)
open Lambda.Labelled (LTerm)
open AG (ActualNet LabelledGraphProjection)
open PortHistory (History)
open FiniteSourceHistory (run)
open LampingProjection (address encode)

/-- An order develops exactly the supplied finite set. It may enumerate
    that set differently and computes its own target. -/
structure Order (fiber : List Path) (source : Lambda.Term) where
  members : List Path
  selected : ∀ p, p ∈ members ↔ p ∈ fiber
  target : Lambda.Term
  step : ParallelStep members source target

/-- Keep the prescribed paths and marked target. Flatency's endpoint
    theorem gives the target required by the original physical event. -/
def Order.atStep (order : Order F src) (old : ParallelStep F src dst) : ParallelStep F src dst :=
  ⟨order.step.paths, order.step.markedTarget, (order.step.reindex F order.selected).complete,
    order.step.target_eq.trans (order.step.endpoint_selection old order.selected)⟩

theorem Order.agree (left right : Order F src) : left.target = right.target :=
  left.step.endpoint_selection right.step (fun p => (left.selected p).trans (right.selected p).symm)

/-- The index counts physical beta events, including those with an empty
    fiber. A different development can be prescribed at every event. -/
abbrev Orders := Nat → (fiber : List Path) → (source : Lambda.Term) → Order fiber source

/-- Every site fiber admits an order, also when it is empty or nested. -/
theorem orders_exist : Nonempty Orders := by
  classical
  refine ⟨fun _ F src => ?_⟩
  let result := ParallelStep.exists_target F src
  exact ⟨F, fun _ => Iff.rfl, result.choose, Classical.choice result.choose_spec⟩

def replay (orders : Orders) (n : Nat) :
    {src dst : Lambda.Term} → ParallelHistory src dst → ParallelHistory src dst
  | _, _, .nil t => .nil t
  | _, _, .cons (F := F) step tail =>
    .cons ((orders n F _).atStep step) (replay orders (n+1) tail)

theorem replay_cons_paths (orders : Orders) (n : Nat) (step : ParallelStep F src mid)
    (tail : ParallelHistory mid dst) :
    (replay orders n (.cons step tail)).derivation.paths =
      (orders n F src).step.paths ++ (replay orders (n+1) tail).derivation.paths := rfl

theorem replay_equivalent (orders : Orders) (n : Nat) (hist : ParallelHistory src dst) :
    PermEq hist (replay orders n hist) := by
  induction hist generalizing n with
  | nil => exact .refl _
  | cons step tail ih =>
    exact .comp (.development step ((orders n _ _).atStep step)) (ih (n+1))

section Graph
variable {B : Type} [Graph.FiniteNames B] {g k : ActualNet B} {root : B}
  {schemas : List AG.Schema} {source target : LTerm}
  {hist : ParallelHistory source.erase target.erase}

/-- Replay the very same physical site witnesses, with their boundary
    isomorphisms and their original labelled source and target at each
    step. The beta constructor indexes the order by its actual syntax fiber.
    Auxiliary events and zero-step graph isomorphisms remain in place. -/
theorem replay_projection (proj : LabelledGraphProjection g k root schemas source target hist)
    (orders : Orders) (n : Nat) :
    LabelledGraphProjection g k root schemas source target (replay orders n hist) := by
  induction proj generalizing n with
  | iso same => exact .iso same
  | @cons g mid k root schema ss src dst target first rest event tail ih =>
    cases event with
    | auxiliary step nonBeta => exact .cons (.auxiliary step nonBeta) (ih n)
    | beta kept site before after complete labels erased =>
      let F := site.betaSyntaxFiber root src.erase
      let old : ParallelStep F src.erase dst.erase := ⟨_,_,complete,erased⟩
      let chosen := (orders n F src.erase).atStep old
      obtain ⟨next,along,_⟩ := Lambda.Labelled.lift_history chosen.derivation.valid src rfl
      have same : next = dst :=
        Lambda.Labelled.ParallelStep.labelled_unique chosen old rfl along labels
      exact .cons (.beta kept site before after chosen.complete (same ▸ along) chosen.target_eq)
        (ih (n+1))

end Graph

private theorem saved {src dst : Lambda.Term} (h : History t q ps s) (start : encode s.erase = src)
    {l r : ParallelHistory src dst} (perm : PermEq l r) :
    h.carried (l.derivation.paths.map address) = h.carried (r.derivation.paths.map address) := by
  subst src
  exact h.carried_permuted perm

/-- Compare any two complete orders for the fiber read from one actual
    beta replacement site. The result gives executable marked source runs
    and equality of incidence for every saved fan cell and address pair. -/
theorem same_site {K B W V : Type} [Graph.FiniteNames K] [Graph.FiniteNames B]
    [Graph.FiniteNames W] [Graph.FiniteNames V] {kept : K → Graph.Label AG.signature}
    (site : AG.PathSite (.beta idx) kept (B := B) (W := W) (V := V)) (root : B)
    (h : History t q ps s)
    (left right : Order (site.betaSyntaxFiber root (encode s.erase)) (encode s.erase)) :
    left.target = right.target ∧
    (∃ u z, run s (left.step.paths.map address) = some u ∧
      run s (right.step.paths.map address) = some z ∧ encode u.erase = left.target ∧ encode z.erase = right.target) ∧
    h.carried (left.step.paths.map address) = h.carried (right.step.paths.map address) := by
  obtain ⟨u,lu,eu⟩ := LampingProjection.replay_history (s := s) left.step.derivation.valid rfl
  obtain ⟨z,rz,ez⟩ := LampingProjection.replay_history (s := s) right.step.derivation.valid rfl
  refine ⟨left.agree right,⟨u,z,lu,rz,eu,ez⟩,?_⟩
  let l := left.atStep (right.step.reindex _ right.selected)
  let r := right.step.reindex _ right.selected
  simpa only [Lambda.ParallelHistory.single_derivation] using
    h.carried_permuted (PermEq.development l r)

section Graph
variable {B : Type} [Graph.FiniteNames B] {g k : ActualNet B} {root : B}
  {schemas : List AG.Schema} {source target : LTerm}
  {hist : ParallelHistory source.erase target.erase}

/-- Two choices throughout one finite labelled graph projection preserve
    the saved fan-port incidence, including absent pairs. Both scripts are
    actual source runs and project to the original labelled target. -/
theorem projection_orders (proj : LabelledGraphProjection g k root schemas source target hist)
    (h : History t q ps s) (start : encode s.erase = source.erase) (left right : Orders) :
    let l := replay left 0 hist
    let r := replay right 0 hist
    LabelledGraphProjection g k root schemas source target l ∧
    LabelledGraphProjection g k root schemas source target r ∧ PermEq l r ∧
    (∃ u z, run s (l.derivation.paths.map address) = some u ∧
      run s (r.derivation.paths.map address) = some z ∧
      encode u.erase = target.erase ∧ encode z.erase = target.erase) ∧
    h.carried (l.derivation.paths.map address) = h.carried (r.derivation.paths.map address) := by
  let l := replay left 0 hist
  let r := replay right 0 hist
  have eqv : PermEq l r := (replay_equivalent left 0 hist).symm.trans (replay_equivalent right 0 hist)
  obtain ⟨u,lu,eu⟩ := LampingProjection.replay_history l.derivation.valid start
  obtain ⟨z,rz,ez⟩ := LampingProjection.replay_history r.derivation.valid start
  exact ⟨replay_projection proj left 0, replay_projection proj right 0, eqv,
    ⟨u,z,lu,rz,eu,ez⟩, saved h start eqv⟩

/-- Read the current binding on the physical endpoint. For each endpoint
    of that wire, trace its occurrence back to the saved fan cell. -/
def incidence (graph : ActualNet B) (root : B) (h : History t q ps s) (ds : List Source.Addr)
    (i j : Bool) (v b : Source.Addr) : Prop :=
  LampingProjection.AccessBinds graph.net root v b ∧ ∃ x y,
    (x,y) ∈ (h.read (PortHistory.graphRead t)).wires i j ∧
    CheckpointPortDescendants.ancestor s ds v = some x ∧
    CheckpointPortDescendants.ancestor s ds b = some y

theorem incidence_eq (ct : t.Closed) (h : History t q ps s) (leg : run s ds = some u)
    (matching : AG.Matches k.net root (encode u.erase)) :
    incidence k root h ds = h.carried ds := by
  funext i j v b
  apply propext
  simp only [incidence, h.graph_eq ct, History.carried, CheckpointPortDescendants.edge_iff leg,
    LampingProjection.accessBinds_iff _ _ matching]
  exact ⟨fun ⟨lex,x,y,old,ancestors⟩ => ⟨x,y,old,lex,ancestors⟩,
    fun ⟨x,y,old,lex,ancestors⟩ => ⟨lex,x,y,old,ancestors⟩⟩

/-- The endpoint graph can be inspected for the descendant wire in either
    order. Every original port constraint remains part of the graph read. -/
theorem projection_incidence (ct : t.Closed)
    (proj : LabelledGraphProjection g k root schemas source target hist)
    (matching : AG.Matches k.net root target.erase) (h : History t q ps s)
    (start : encode s.erase = source.erase) (left right : Orders) :
    let ls := (replay left 0 hist).derivation.paths.map address
    let rs := (replay right 0 hist).derivation.paths.map address
    incidence k root h ls = h.carried ls ∧ incidence k root h ls = incidence k root h rs := by
  obtain ⟨_,_,_,⟨u,z,lu,rz,eu,ez⟩,both⟩ := projection_orders proj h start left right
  have leftRead := incidence_eq ct h lu (eu.symm ▸ matching)
  have rightRead := incidence_eq ct h rz (ez.symm ▸ matching)
  exact ⟨leftRead,leftRead.trans (both.trans rightRead.symm)⟩

end Graph
end S8S10.PortOrigin.LampingSitePortOrders
