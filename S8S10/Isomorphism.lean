import S8S10.Interaction

namespace S8S10

/-- Relabel internal nodes only. Interface pins and slot numbers remain observable. -/
def renameEndpoint (f : Nat → Nat) : Endpoint → Endpoint
  | .pin i => .pin i
  | .port n s => .port (f n) s

def Net.renameNodes (g : Net α) (f : Nat → Nat) : Net α :=
  ⟨g.nodes.map (fun (n, a) => (f n, a)),
   g.wires.map (fun (x, y) => (renameEndpoint f x, renameEndpoint f y))⟩

/-- Purely presentational changes: fresh addresses, table order, and wire orientation.
    This quotient does not delete unreachable cells. -/
inductive Presentation {α : Type} : Net α → Net α → Prop where
  | rename (g : Net α) (f inv : Nat → Nat) (left : ∀ i, inv (f i) = i)
      (right : ∀ i, f (inv i) = i) : Presentation g (g.renameNodes f)
  | order {g h : Net α} (nodes : g.nodes.Perm h.nodes) (wires : g.wires.Perm h.wires) :
      Presentation g h
  | flip (g : Net α) (x y : Endpoint) (rest : List (Endpoint × Endpoint))
      (w : g.wires = (x, y) :: rest) : Presentation g ⟨g.nodes, (y, x) :: rest⟩

abbrev Graph (α : Type) := Quot (@Presentation α)

def graphOf (g : Net α) : Graph α := Quot.mk _ g

theorem graphOf_rename (g : Net α) (f inv : Nat → Nat) (l : ∀ i, inv (f i) = i)
    (r : ∀ i, f (inv i) = i) : graphOf g = graphOf (g.renameNodes f) :=
  Quot.sound (.rename g f inv l r)

end S8S10
