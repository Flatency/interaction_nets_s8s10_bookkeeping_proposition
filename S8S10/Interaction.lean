import Std

namespace S8S10

inductive Polarity | pos | neg
  deriving Repr, DecidableEq, Inhabited

def Polarity.flip : Polarity → Polarity | .pos => .neg | .neg => .pos

inductive Tag
  | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos | dupNeg | dupPos
  deriving Repr, DecidableEq, Inhabited

def Tag.principal : Tag → Polarity
  | .lam | .lapp | .nfrcPos | .eraPos | .dupPos => .pos
  | .app | .frc | .nfrcNeg | .eraNeg | .dupNeg => .neg

/-- Auxiliary ports in physical slot order; the principal always occupies slot zero. -/
def Tag.aux : Tag → List Polarity
  | .lam => [.pos, .neg]
  | .app => [.neg, .pos]
  | .lapp | .dupPos => [.neg, .neg]
  | .frc | .nfrcNeg => [.pos]
  | .nfrcPos => [.neg]
  | .eraNeg | .eraPos => []
  | .dupNeg => [.pos, .pos]

def Tag.ports (a : Tag) := a.principal :: a.aux

structure Signature (α : Type) where
  principal : α → Polarity
  aux : α → List Polarity

def nativeSignature : Signature Tag := ⟨Tag.principal, Tag.aux⟩

inductive Endpoint | pin (index : Nat) | port (node slot : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev Wire := Endpoint × Endpoint

/-- Finite open graph. Distinct boundary pins are inert and have no node label. -/
structure Net (α : Type) where
  nodes : List (Nat × α)
  wires : List Wire
  deriving Repr, DecidableEq, BEq, Inhabited

def Net.mapLabels (f : α → β) (g : Net α) : Net β :=
  ⟨g.nodes.map (fun (id, a) => (id, f a)), g.wires⟩

def Net.portList (s : Signature α) (boundary : List Polarity) (g : Net α) :
    List (Endpoint × Polarity) :=
  (boundary.zipIdx.map fun (p, k) => (.pin k, p)) ++
    (g.nodes.flatMap fun (id, a) =>
      ((s.principal a :: s.aux a).zipIdx.map fun (p, k) => (.port id k, p)))

def Net.polarized (s : Signature α) (boundary : List Polarity) (g : Net α) : Bool :=
  let ports := g.portList s boundary
  g.wires.all fun (u, v) =>
    match ports.lookup u, ports.lookup v with
    | some p, some q => p.flip == q
    | _, _ => false

/-- Every declared pin and port is consumed exactly once, with opposite signs on every wire. -/
def Net.wellFormedB (s : Signature α) (boundary : List Polarity) (g : Net α) : Bool :=
  let ends := g.wires.flatMap fun (u,v) => [u,v]
  decide (g.nodes.map Prod.fst).Nodup &&
  decide ends.Nodup &&
  (g.portList s boundary).all (fun entry => ends.contains entry.1) &&
  g.polarized s boundary

abbrev Net.WellFormed (s : Signature α) (boundary : List Polarity) (g : Net α) : Prop :=
  g.wellFormedB s boundary = true

def Net.HasWire (g : Net α) (u v : Endpoint) : Prop :=
  (u, v) ∈ g.wires ∨ (v, u) ∈ g.wires

def ActiveAt (s : Signature α) (g : Net α) (i j : Nat) (a b : α) : Prop :=
  i ≠ j ∧ (i, a) ∈ g.nodes ∧ (j, b) ∈ g.nodes ∧
  s.principal a = .pos ∧ s.principal b = .neg ∧ g.HasWire (.port i 0) (.port j 0)

/-- The RHS may refer only to its own nodes and the two ordered lists of auxiliary pins.
The sign of an external pin is dual to the slot it replaces. -/
def rhsBoundary (s : Signature α) (a b : α) : List Polarity :=
  (s.aux a ++ s.aux b).map Polarity.flip

abbrev ValidRHS (s : Signature α) (a b : α) (rhs : Net α) : Prop :=
  rhs.WellFormed s (rhsBoundary s a b)

private def fresh : List (Nat × α) → Nat
  | [] => 0
  | (i, _) :: ns => max (i + 1) (fresh ns)

def Net.nextId (g : Net α) : Nat := fresh g.nodes

theorem Net.lt_nextId_of_mem {g : Net α} (h : (i, a) ∈ g.nodes) : i < g.nextId := by
  rcases g with ⟨ns, es⟩
  unfold Net.nextId
  change (i, a) ∈ ns at h
  change i < fresh ns
  induction ns with
  | nil => simp at h
  | cons head ns ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

theorem Net.fresh_disjoint {g : Net α} (h : (i, a) ∈ g.nodes) (k : Nat) :
    i ≠ g.nextId + k := by have := g.lt_nextId_of_mem h; omega

private def outside {α} (i j : Nat) (n : Nat × α) : Bool := n.1 != i && n.1 != j

namespace ContractWire

inductive Joint | outer (e : Endpoint) | socket (n : Nat)
  deriving DecidableEq, BEq

instance : LawfulBEq Joint where
  eq_of_beq := by
    intro x y eq
    cases x <;> cases y <;> simp_all [BEq.beq,instBEqJoint.beq]
  rfl := by
    intro x
    cases x <;> simp [BEq.beq,instBEqJoint.beq]

abbrev Link := Joint × Joint

def oldEnd (i j width : Nat) : Endpoint → Option Joint
  | .pin k => some (.outer (.pin k))
  | .port n k =>
    if n == i then (if k == 0 then none else some (.socket (k - 1)))
    else if n == j then (if k == 0 then none else some (.socket (width + (k - 1))))
    else some (.outer (.port n k))

def newEnd (base : Nat) : Endpoint → Joint
  | .pin k => .socket k
  | .port n k => .outer (.port (base + n) k)

def both (f : Endpoint → Option Joint) (w : Wire) : Option Link := do
  return (← f w.1, ← f w.2)

def remote (v : Joint) (w : Link) : Option Joint :=
  if w.1 == v then some w.2 else if w.2 == v then some w.1 else none

def misses (v : Joint) (w : Link) : Bool := w.1 != v && w.2 != v

/-- Suppress a degree-two socket. A closed wire with no surviving port disappears. -/
def suppress (k : Nat) (ws : List Link) : List Link :=
  let socket := Joint.socket k
  let keep := ws.filter (misses socket)
  match ws.filterMap (remote socket) with
  | [u, v] => (u, v) :: keep
  | _ => keep

def leave : Link → Option Wire
  | (.outer u, .outer v) => some (u, v)
  | _ => none

end ContractWire

open ContractWire

/-- Replace a pair in an arbitrary wire context. The allocator depends on the context, but
the rule's choice of patch does not. Old-to-old auxiliary links are allowed. -/
def contract (s : Signature α) (g : Net α) (i j : Nat) (a b : α) (rhs : Net α) : Net α :=
  let residents := g.nodes.filter (outside i j)
  let born := rhs.nodes.map fun (n, x) => (g.nextId + n, x)
  let frame := g.wires.filterMap (both (oldEnd i j (s.aux a).length))
  let patch := rhs.wires.map fun (u,v) => (newEnd g.nextId u, newEnd g.nextId v)
  let holes := List.range ((s.aux a).length + (s.aux b).length)
  ⟨residents ++ born, (holes.foldl (fun ws k => suppress k ws) (frame ++ patch)).filterMap leave⟩

abbrev RuleTable (α : Type) := α → α → Option (Net α)

inductive LocalStep (s : Signature α) (table : RuleTable α) : Net α → Net α → Prop where
  | fire {g i j a b rhs} (active : ActiveAt s g i j a b)
      (choice : table a b = some rhs) (typed : ValidRHS s a b rhs) :
      LocalStep s table g (contract s g i j a b rhs)

theorem table_context_independent {t : RuleTable α} {a b : α}
    (h₁ : t a b = some r₁) (h₂ : t a b = some r₂) : r₁ = r₂ :=
  Option.some.inj (h₁.symm.trans h₂)

theorem contract_size (s : Signature α) (g rhs : Net α) (i j : Nat) (a b : α) :
    (contract s g i j a b rhs).nodes.length =
      (g.nodes.filter (fun n => n.1 != i && n.1 != j)).length + rhs.nodes.length := by
  simp only [contract, List.length_append, List.length_map]
  rfl

theorem contract_retains_node {s : Signature α} {g rhs : Net α}
    (h : (n, x) ∈ g.nodes) (hi : n ≠ i) (hj : n ≠ j) :
    (n, x) ∈ (contract s g i j a b rhs).nodes := by
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [outside, hi, hj]⟩)

/-- A frame endpoint is not a port of either contracted node. -/
def Endpoint.away (i j : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n ≠ i ∧ n ≠ j

private theorem oldEnd_away (h : e.away i j) : oldEnd i j w e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port n k => obtain ⟨hi, hj⟩ := h; simp [oldEnd, hi, hj]

private theorem suppress_keeps {u v : Endpoint} (h : (Joint.outer u, .outer v) ∈ ws) :
    (Joint.outer u, .outer v) ∈ suppress k ws := by
  have hm : (Joint.outer u, .outer v) ∈ ws.filter (misses (.socket k)) :=
    List.mem_filter.mpr ⟨h, rfl⟩
  simp only [suppress]
  split <;> simp_all

private theorem fold_keeps (ks : List Nat) {ws : List Link}
    (h : (Joint.outer u, .outer v) ∈ ws) :
    (Joint.outer u, .outer v) ∈ ks.foldl (fun es k => suppress k es) ws := by
  induction ks generalizing ws with
  | nil => exact h
  | cons k ks ih => exact ih (suppress_keeps h)

theorem contract_retains_wire {s : Signature α} {g rhs : Net α}
    (h : (u, v) ∈ g.wires) (hu : u.away i j) (hv : v.away i j) :
    (u, v) ∈ (contract s g i j a b rhs).wires := by
  apply List.mem_filterMap.mpr
  refine ⟨(.outer u, .outer v), fold_keeps _ (List.mem_append_left _ ?_), rfl⟩
  exact List.mem_filterMap.mpr ⟨(u,v), h, by simp [both, oldEnd_away hu, oldEnd_away hv]⟩

/-- Internal wires of the patch survive socket suppression in every ambient
    net, with both newborn IDs offset by the same fresh base. -/
theorem contract_internal_wire (s : Signature α) (g : Net α) (i j : Nat) (a b : α)
    {rhs : Net α} (h : rhs.HasWire (.port x k) (.port y l)) :
    (contract s g i j a b rhs).HasWire (.port (g.nextId + x) k) (.port (g.nextId + y) l) := by
  have keep {x k y l} (edge : (Endpoint.port x k, Endpoint.port y l) ∈ rhs.wires) :
      (Endpoint.port (g.nextId + x) k, Endpoint.port (g.nextId + y) l) ∈
        (contract s g i j a b rhs).wires := by
    apply List.mem_filterMap.mpr
    refine ⟨_, fold_keeps _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,edge,rfl⟩)), rfl⟩
  exact h.elim (Or.inl ∘ keep) (Or.inr ∘ keep)

end S8S10
