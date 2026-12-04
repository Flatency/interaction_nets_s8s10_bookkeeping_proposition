import S8S10.BinderUsePartition

namespace S8S10.PortOrigin.CompiledSiteNames

open Compiler
open Compiler.BinderUsePartition (Tree layout build_layout)

/-- A binder route starts at the lambda's use tree; false takes the left
    half and true takes the right half. Syntax nodes use just their address. -/
inductive Role where
  | syntax
  | eraser (route : List Bool)
  | fork (route : List Bool)
  deriving DecidableEq, Repr

inductive Name where
  | root
  | site (address : List Branch) (role : Role)
  deriving DecidableEq, Repr

abbrev Node := Nat × Tag
abbrev Site := List Branch × Role
abbrev TreeSite := List Bool × Bool

structure Index (α : Type) where
  keys : List α
  read : α → Option Node

private def Index.Covers (i : Index α) (n : Node) : Prop :=
  ∃ k ∈ i.keys, i.read k = some n

def child (b : α) (k : List α × β) : List α × β := (b :: k.1,k.2)

def treeIndex : Tree α → Index TreeSite
  | .erase n => ⟨[([],false)],fun | ([],false) => some (n,.eraNeg) | _ => none⟩
  | .leaf _ => ⟨[],fun _ => none⟩
  | .fork n l r =>
    let a := treeIndex l
    let b := treeIndex r
    ⟨([],true) :: (a.keys.map (child false) ++ b.keys.map (child true)),fun
      | ([],true) => some (n,.dupNeg)
      | (false :: p,k) => a.read (p,k)
      | (true :: p,k) => b.read (p,k)
      | _ => none⟩

private theorem tree_cover (t : Tree α) (n : Node) (live : n ∈ t.nodes) : (treeIndex t).Covers n := by
  induction t with
  | erase id =>
    obtain rfl := List.mem_singleton.mp live
    exact ⟨([],false),by simp [treeIndex],rfl⟩
  | leaf => cases live
  | fork id l r hl hr =>
    simp only [Tree.nodes,List.mem_append,List.mem_singleton] at live
    rcases live with (right | left) | rfl
    · obtain ⟨⟨p,k⟩,mem,hit⟩ := hr right
      exact ⟨child true (p,k),List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem mem)),hit⟩
    · obtain ⟨⟨p,k⟩,mem,hit⟩ := hl left
      exact ⟨child false (p,k),List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mem)),hit⟩
    · exact ⟨([],true),List.mem_cons_self,rfl⟩

def binderKey : TreeSite → Site
  | (p,false) => ([],.eraser p)
  | (p,true) => ([],.fork p)

def lamIndex (id : Nat) (body : Index Site) (wires : Index TreeSite) : Index Site :=
  ⟨([], .syntax) :: (body.keys.map (child .body) ++ wires.keys.map binderKey),fun
    | ([],.syntax) => some (id,.lam)
    | ([],.eraser p) => wires.read (p,false)
    | ([],.fork p) => wires.read (p,true)
    | (.body :: p,k) => body.read (p,k)
    | _ => none⟩

def appIndex (id : Nat) (tag : Tag) (left right : Index Site) : Index Site :=
  ⟨([], .syntax) :: (left.keys.map (child .fn) ++ right.keys.map (child .arg)),fun
    | ([],.syntax) => some (id,tag)
    | (.fn :: p,k) => left.read (p,k)
    | (.arg :: p,k) => right.read (p,k)
    | _ => none⟩

/-- Follow the compiler's own child builders and the balanced layout of
    its binder sinks. All keys inside the index are relative source paths. -/
def termIndex (A : Placement) (path : List Branch) (sink : Endpoint) (s : Builder) : Term → Index Site
  | .var _ => ⟨[],fun _ => none⟩
  | .lam b =>
    let st := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) st b
    lamIndex s.next (termIndex A (path ++ [.body]) (.port s.next 2) st b)
      (treeIndex (layout body.1.next (binderSinks body.2)))
  | .app f a =>
    let active := A path
    let tag := if active then Tag.app else .lapp
    let st := (s.cell tag).link sink (.port s.next (if active then 2 else 0))
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let left := (emit A (path ++ [.fn]) fn st f).1
    appIndex s.next tag (termIndex A (path ++ [.fn]) fn st f)
      (termIndex A (path ++ [.arg]) (.port s.next 1) left a)

private theorem term_cover (t : Term) (A : Placement) (path : List Branch) (sink : Endpoint)
    (s : Builder) (n : Node) (live : n ∈ (emit A path sink s t).1.nodes) :
    n ∈ s.nodes ∨ (termIndex A path sink s t).Covers n := by
  induction t generalizing path sink s with
  | var => exact .inl live
  | lam b ih =>
    let st := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) st b
    let uses := binderSinks body.2
    let tr := layout body.1.next uses
    change n ∈ (bindTree body.1 (.port s.next 1) uses).nodes at live
    have built : (bindTree body.1 (.port s.next 1) uses).nodes = tr.nodes ++ body.1.nodes := by
      simpa only [List.map_id] using (build_layout (id : Endpoint → Endpoint) body.1 (.port s.next 1) uses).2.1
    rcases List.mem_append.mp (built ▸ live) with wire | within
    · obtain ⟨⟨p,k⟩,mem,hit⟩ := tree_cover tr n wire
      refine .inr ⟨binderKey (p,k),List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem mem)),?_⟩
      cases k <;> exact hit
    · rcases ih _ _ st within with before | ⟨⟨p,k⟩,mem,hit⟩
      · change n ∈ (s.next,Tag.lam) :: s.nodes at before
        rcases List.mem_cons.mp before with rfl | old
        · exact .inr ⟨([],.syntax),List.mem_cons_self,rfl⟩
        · exact .inl old
      · exact .inr ⟨child .body (p,k),List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem mem)),hit⟩
  | app f a hf ha =>
    let active := A path
    let tag := if active then Tag.app else .lapp
    let st := (s.cell tag).link sink (.port s.next (if active then 2 else 0))
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let left := (emit A (path ++ [.fn]) fn st f).1
    rcases ha _ _ left live with prior | ⟨⟨p,k⟩,mem,hit⟩
    · rcases hf _ fn st prior with before | ⟨⟨p,k⟩,mem,hit⟩
      · change n ∈ (s.next,tag) :: s.nodes at before
        rcases List.mem_cons.mp before with rfl | old
        · exact .inr ⟨([],.syntax),List.mem_cons_self,rfl⟩
        · exact .inl old
      · exact .inr ⟨child .fn (p,k),List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem mem)),hit⟩
    · exact .inr ⟨child .arg (p,k),List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem mem)),hit⟩

def index (A : Placement) (t : Term) : Index Name :=
  let sites := termIndex A [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ t
  ⟨.root :: sites.keys.map (fun k => .site k.1 k.2),fun
    | .root => some (0,.nfrcNeg)
    | .site p k => sites.read (p,k)⟩

/-- Resolve a physical id and tag from a source name for this placement. -/
def resolve (A : Placement) (t : Term) (name : Name) : Option (Nat × Tag) := (index A t).read name

/-- Name an actual compiled node using only the source tree or a balanced
    binder route. A variable occurrence is a wire and has no syntax node. -/
def seed (A : Placement) (t : Term) (id : Nat) (tag : Tag) : Option Name :=
  if (id,tag) ∈ (compileRoot A t).nodes then
    (index A t).keys.find? (fun name => resolve A t name == some (id,tag))
  else none

theorem seed_resolves {id : Nat} (hit : seed A t id tag = some name) : resolve A t name = some (id,tag) := by
  unfold seed at hit
  split at hit
  · exact beq_iff_eq.mp (List.find?_some (p := fun n => resolve A t n == some (id,tag)) hit)
  · contradiction

theorem seed_injective (x : seed A t i k = some name) (y : seed A t j l = some name) :
    i = j ∧ k = l := Prod.mk.inj (Option.some.inj ((seed_resolves x).symm.trans (seed_resolves y)))

theorem seed_total {id : Nat} (live : (id,tag) ∈ (compileRoot A t).nodes) : ∃ name, seed A t id tag = some name := by
  have raw := List.mem_reverse.mp live
  have covered : (index A t).Covers (id,tag) := by
    rcases term_cover t A [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ _ raw with init | fromTerm
    · have same : (id,tag) = (0,Tag.nfrcNeg) := List.mem_singleton.mp init
      exact ⟨.root,List.mem_cons_self,congrArg some same.symm⟩
    · obtain ⟨⟨p,k⟩,mem,hit⟩ := fromTerm
      exact ⟨.site p k,List.mem_cons_of_mem _ (List.mem_map_of_mem mem),hit⟩
  obtain ⟨name,mem,eq⟩ := covered
  simp only [seed,if_pos live]
  exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨name,mem,beq_iff_eq.mpr eq⟩)

theorem seed_domain {id : Nat} : (∃ name, seed A t id tag = some name) ↔ (id,tag) ∈ (compileRoot A t).nodes := by
  refine ⟨?_,seed_total⟩
  rintro ⟨name,hit⟩
  by_cases live : (id,tag) ∈ (compileRoot A t).nodes
  · exact live
  · simp [seed,live] at hit

/-- The inner lambda has no uses. The outer lambda has four uses and its
    balanced tree has two distinct child forks. -/
theorem four_uses :
    let t : Term := .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 1)))))
    ([(0,.nfrcNeg),(2,.lam),(6,.eraNeg),(7,.dupNeg),(8,.dupNeg),(9,.dupNeg)] : List (Nat × Tag)).map
        (fun n => seed allLAPP t n.1 n.2) =
      ([.root,.site [.body] .syntax,.site [.body] (.eraser []),.site [] (.fork []),
        .site [] (.fork [false]),.site [] (.fork [true])] : List Name).map some := by decide +kernel

end S8S10.PortOrigin.CompiledSiteNames
