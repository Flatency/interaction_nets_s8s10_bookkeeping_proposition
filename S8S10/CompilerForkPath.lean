import S8S10.CompiledForks

namespace S8S10.PortOrigin.CompilerForkPath

open Compiler.CompiledForks (Origin rootLookup)
open Source (Addr)

/-- Lexical positions relative to the body of the owning lambda, in compiler order. -/
def arm (d : Origin) (branch : Bool) : List Addr :=
  (if branch then d.right else d.left).uses.map Prod.fst

def positions (d : Origin) : List Addr := arm d false ++ arm d true

def first : List (Nat × Bool) → Nat → Nat
  | [], last => last
  | (n, _) :: _, _ => n

private instance (g : Net Tag) (u v : Endpoint) : Decidable (g.HasWire u v) := by
  unfold Net.HasWire
  infer_instance

/-- One physical edge and the lexical restriction across it. -/
def edge (g : Net Tag) (fork : Nat → Option Origin) (n : Nat) (b : Bool) (child : Nat) : Bool :=
  match fork n, fork child with
  | some a, some c =>
    decide (g.HasWire (.port n (if b then 2 else 1)) (.port child 0) ∧
      a.owner = c.owner ∧ arm a b = positions c)
  | _, _ => false

/-- Ancestors are listed outermost first. The final fork has no selected auxiliary. -/
def linked (g : Net Tag) (fork : Nat → Option Origin) : List (Nat × Bool) → Nat → Bool
  | [], last => (fork last).isSome
  | (n, b) :: rest, last => edge g fork n b (first rest last) && linked g fork rest last

theorem edge_spec (h : edge g fork n b child = true) :
    ∃ a c, fork n = some a ∧ fork child = some c ∧
      g.HasWire (.port n (if b then 2 else 1)) (.port child 0) ∧
      a.owner = c.owner ∧ arm a b = positions c := by
  cases ha : fork n <;> cases hc : fork child <;> simp_all [edge]

theorem linked_last (h : linked g fork chain last = true) : ∃ d, fork last = some d := by
  induction chain with
  | nil => exact Option.isSome_iff_exists.mp h
  | cons p rest ih => exact ih (Bool.and_eq_true_iff.mp h).2

/-- Every consecutive pair has a wire from the selected auxiliary to the next principal. -/
theorem linked_edge (h : linked g fork (before ++ (n, b) :: rest) last = true) :
    edge g fork n b (first rest last) = true := by
  induction before with
  | nil => exact (Bool.and_eq_true_iff.mp h).1
  | cons p ps ih => exact ih (Bool.and_eq_true_iff.mp h).2

theorem arm_infix (d : Origin) (b : Bool) : List.IsInfix (arm d b) (positions d) := by
  cases b
  · exact List.infix_append_left
  · exact List.infix_append_right

private theorem linked_first (h : linked g fork chain last = true) (found : fork last = some leaf) :
    ∃ root, fork (first chain last) = some root ∧ root.owner = leaf.owner ∧
      List.IsInfix (positions leaf) (positions root) := by
  induction chain with
  | nil => exact ⟨leaf, found, rfl, List.infix_rfl⟩
  | cons p rest ih =>
    obtain ⟨step, tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a, c, ha, hc, _, owner, order⟩ := edge_spec step
    obtain ⟨child, hit, same, segment⟩ := ih tail
    have eq := Option.some.inj (hc.symm.trans hit)
    subst child
    exact ⟨a, ha, owner.trans same, segment.trans (order ▸ arm_infix a p.2)⟩

/-- At arbitrary depth the entire final partition is a contiguous ordered segment
    of every selected ancestor arm, and all recovered descriptors have one owner. -/
theorem linked_ancestor (h : linked g fork chain last = true) (found : fork last = some leaf)
    (member : (n, b) ∈ chain) :
    ∃ a, fork n = some a ∧ a.owner = leaf.owner ∧ List.IsInfix (positions leaf) (arm a b) := by
  induction chain with
  | nil => cases member
  | cons p rest ih =>
    obtain ⟨step, tail⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp member with eq | below
    · subst p
      obtain ⟨a, c, ha, hc, _, owner, order⟩ := edge_spec step
      obtain ⟨child, hit, same, segment⟩ := linked_first tail found
      obtain rfl := Option.some.inj (hc.symm.trans hit)
      exact ⟨a, ha, owner.trans same, order ▸ segment⟩
    · exact ih tail below

/-- Each use at the final fork resolves in the original term to the common
    lambda and belongs to the selected arm of every listed ancestor. -/
theorem linked_lexical {A : Placement} {t : Term}
    (h : linked (compileRoot A t) (rootLookup A t) chain last = true) :
    ∃ leaf, rootLookup A t last = some leaf ∧
      ∀ p ∈ positions leaf,
        Source.binderAt t (leaf.owner ++ .body :: p) = some leaf.owner ∧
        ∀ n b, (n, b) ∈ chain → ∃ a, rootLookup A t n = some a ∧
          a.owner = leaf.owner ∧ p ∈ arm a b := by
  obtain ⟨leaf, found⟩ := linked_last h
  have live := (Compiler.CompiledForks.rootLookup_domain A t last).mp
    (Option.isSome_iff_exists.mpr ⟨leaf, found⟩)
  obtain ⟨d, hit, valid⟩ := Compiler.CompiledForks.compileRoot_fork A t last live
  obtain rfl := Option.some.inj (hit.symm.trans found)
  refine ⟨_, found, fun p hp => ⟨valid.absolute_binder ?_, ?_⟩⟩
  · simpa [List.map_append, positions, arm] using hp
  · intro n b member
    obtain ⟨a, atNode, owner, subset⟩ := linked_ancestor h found member
    exact ⟨a, atNode, owner, subset.subset hp⟩

end S8S10.PortOrigin.CompilerForkPath
