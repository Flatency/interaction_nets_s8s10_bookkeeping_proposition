import S8S10.ClassicalNativeWires
import S8S10.PassiveReadNormal
import Lamping.Lamping.ActionLocalAncestors

namespace S8S10.NativeClassicalPaths

open Lamping AG ClassicalNativeWires

private def operator : Tag → Option Op
  | .dupPos | .dupNeg => some .fan
  | .lam => some .lam
  | .app => some .app
  | _ => none

/-- Physical turns consult the native node label, the numbered ports and
    the assigned level. The S8S10 net has no port casts or typed AG nodes. -/
inductive Turn (net : Net Tag) (level : Nat → Nat) : Endpoint → Endpoint → Context → Context → Prop
  | node {n tag f} (p q : Port (.op f)) {a b}
      (present : Readback.label net n = some tag) (op : operator tag = some f)
      (pass : Traversal (level n) (.op f) p q a b) :
      Turn net level (.port n (slot f p)) (.port n (slot f q)) a b

/-- Consecutive visits cross actual native wires. The list records repeated
    visits, and contexts are threaded from one visit to the next. -/
inductive Labelled (net : Net Tag) (level : Nat → Nat) : List Endpoint → Context → Context → Prop
  | single (e a) : Labelled net level [e] a a
  | cons {e f es arrives a b c} (wire : Readback.mate net e = some arrives)
      (turn : Turn net level arrives f a b) (rest : Labelled net level (f :: es) b c) :
      Labelled net level (e :: f :: es) a c

def beforeLevel (r : Rule) (i j : Nat) (order : i < j) (n : Nat) : Nat :=
  if (n == 0) == r.positiveActive then (r.schema i j order).low else (r.schema i j order).high

def afterLevel (r : Rule) (i j n : Nat) : Nat :=
  match r with
  | .commNegative => if n < 2 then i else j
  | _ => if n < 2 then j else i

def lhs (r : Rule) := AffineAdminPatch.redex r.tags.1 r.tags.2
def rhs (r : Rule) := (nativeRhs r.bit r.tags.1 r.tags.2).getD ⟨[],[]⟩

theorem built (r : Rule) : nativeRhs r.bit r.tags.1 r.tags.2 = some (rhs r) := by cases r <;> rfl

private theorem before_turn (r : Rule) (i j : Nat) (order : i < j)
    {x y : AG.Endpoint (r.schema i j order).left}
    (h : LabelledTurn (r.schema i j order).left x y a b) :
    Turn (lhs r) (beforeLevel r i j order) (r.before i j order x) (r.before i j order y) a b := by
  cases r <;> cases h with
  | node n p q pass =>
    rcases n with ⟨⟩ | ⟨⟩
    all_goals exact .node p q rfl rfl pass
  | transparent w => cases w

private theorem after_turn (r : Rule) (i j : Nat) (order : i < j)
    {x y : AG.Endpoint (r.schema i j order).right.net}
    (h : LabelledTurn (r.schema i j order).right.net x y a b) :
    Turn (rhs r) (afterLevel r i j) (r.after i j order x) (r.after i j order y) a b := by
  cases r <;> cases h with
  | node n p q pass =>
    first
    | rcases n with branch | aux <;> first | cases branch | cases aux
    | cases n
    all_goals exact .node p q rfl rfl pass
  | transparent w => cases w

private theorem transport {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g : Lamping.Graph.Net AG.signature N B W} (map : AG.Endpoint g → Endpoint)
    {edges : List (AG.Endpoint g)}
    (wire : ∀ e, Readback.mate net (map e) = some (map (g.wire e)))
    (turn : ∀ {x y a b}, LabelledTurn g x y a b → Turn net level (map x) (map y) a b)
    (path : Labelling g edges a b) : Labelled net level (edges.map map) a b := by
  induction path with
  | single => exact .single _ _
  | cons h _ rest => exact .cons (wire _) (turn h) rest

theorem before_path (r : Rule) (i j : Nat) (order : i < j)
    {edges : List (AG.Endpoint (r.schema i j order).left)}
    (h : Labelling (r.schema i j order).left edges a b) :
    Labelled (lhs r) (beforeLevel r i j order) (edges.map (r.before i j order)) a b :=
  transport _ (before_wire r i j order) (before_turn r i j order) h

theorem after_path (r : Rule) (i j : Nat) (order : i < j)
    {edges : List (AG.Endpoint (r.schema i j order).right.net)}
    (h : Labelling (r.schema i j order).right.net edges a b) :
    Labelled (rhs r) (afterLevel r i j) (edges.map (r.after i j order)) a b :=
  transport _ (fun e => by simpa only [built, Option.bind_some] using after_wire r i j order e)
    (after_turn r i j order) h

section
variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
  [Lamping.Graph.FiniteNames W] {g : Lamping.Graph.Net AG.signature N B W}

private structure NodePorts (map : AG.Endpoint g → Endpoint) (n height : Nat) (f : Op) where
  port : Port (.op f) → AG.Endpoint g
  exactPort : ∀ p, map (port p) = .port n (slot f p)
  crosses : ∀ {p q a b}, Traversal height (.op f) p q a b → LabelledTurn g (port p) (port q) a b

private theorem reflect_turn {map : AG.Endpoint g → Endpoint} (inj : Function.Injective map)
    (nodes : ∀ {n tag f}, Readback.label net n = some tag → operator tag = some f →
      Nonempty (NodePorts map n (level n) f))
    {x y : AG.Endpoint g} (h : Turn net level (map x) (map y) a b) : LabelledTurn g x y a b := by
  generalize hx : map x = ex at h
  generalize hy : map y = ey at h
  cases h with
  | node p q present tag pass =>
    obtain ⟨loc⟩ := nodes present tag
    have left := inj (hx.trans (loc.exactPort p).symm)
    have right := inj (hy.trans (loc.exactPort q).symm)
    rw [left, right]
    exact loc.crosses pass

private theorem reflect_path {map : AG.Endpoint g → Endpoint}
    (wire : ∀ e, Readback.mate net (map e) = some (map (g.wire e)))
    (turn : ∀ {x y a b}, Turn net level (map x) (map y) a b → LabelledTurn g x y a b)
    (edges : List (AG.Endpoint g)) {a b : Context} (h : Labelled net level (edges.map map) a b) :
    Labelling g edges a b := by
  induction edges generalizing a with
  | nil => cases h
  | cons e es ih =>
    cases es with
    | nil => cases h; exact .single _ _
    | cons f fs =>
      cases h with
      | cons found t tail =>
        cases Option.some.inj (found.symm.trans (wire e))
        exact .cons (turn t) (ih tail)
end

private theorem left_nodes (r : Rule) (i j : Nat) (order : i < j) {n tag f}
    (present : Readback.label (lhs r) n = some tag) (op : operator tag = some f) :
    Nonempty (NodePorts (r.before i j order) n (beforeLevel r i j order n) f) := by
  have mem := PassiveReadNormal.label_live present
  cases r <;> simp only [lhs, AffineAdminPatch.redex, Rule.tags, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  all_goals rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases op
  all_goals first
    | exact ⟨⟨fun p => .inl ⟨.inl (),p⟩, fun _ => rfl, fun pass => .node _ _ _ pass⟩⟩
    | exact ⟨⟨fun p => .inl ⟨.inr (),p⟩, fun _ => rfl, fun pass => .node _ _ _ pass⟩⟩

private theorem right_rows (r : Rule) : (rhs r).nodes = match r with
    | .beta | .ann => []
    | .copyApp => [(0,.app),(1,.app),(2,.dupNeg),(3,.dupPos)]
    | .copyLam => [(0,.lam),(1,.lam),(2,.dupPos),(3,.dupNeg)]
    | .commNegative | .commPositive => [(0,.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] := by
  cases r <;> rfl

private theorem right_nodes (r : Rule) (i j : Nat) (order : i < j) {n tag f}
    (present : Readback.label (rhs r) n = some tag) (op : operator tag = some f) :
    Nonempty (NodePorts (r.after i j order) n (afterLevel r i j n) f) := by
  have mem := PassiveReadNormal.label_live present
  rw [right_rows] at mem
  cases r <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  all_goals first | contradiction | rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases op
  all_goals first
    | exact ⟨⟨fun p => .inl ⟨.inl false,p⟩, fun _ => rfl, fun pass => .node _ _ _ pass⟩⟩
    | exact ⟨⟨fun p => .inl ⟨.inl true,p⟩, fun _ => rfl, fun pass => .node _ _ _ pass⟩⟩
    | exact ⟨⟨fun p => .inl ⟨.inr false,p⟩, fun _ => rfl, fun pass => .node _ _ _ pass⟩⟩
    | exact ⟨⟨fun p => .inl ⟨.inr true,p⟩, fun _ => rfl, fun pass => .node _ _ _ pass⟩⟩

/-- Reading a typed sequence of ports on the native patch detects exactly
    the same context constraints, in both the original and rewritten net. -/
theorem paths_iff (r : Rule) (i j : Nat) (order : i < j) (a b : Context) :
    (∀ es, Labelled (lhs r) (beforeLevel r i j order) (List.map (r.before i j order) es) a b ↔
      Labelling (r.schema i j order).left es a b) ∧
    (∀ es, Labelled (rhs r) (afterLevel r i j) (List.map (r.after i j order) es) a b ↔
      Labelling (r.schema i j order).right.net es a b) := by
  obtain ⟨left,right,_⟩ := exact_ports r i j order
  constructor <;> intro es
  · exact ⟨reflect_path (before_wire r i j order) (reflect_turn left (left_nodes r i j order)) es,
      before_path r i j order⟩
  · exact ⟨reflect_path (fun e => by simpa only [built, Option.bind_some] using after_wire r i j order e)
      (reflect_turn right (right_nodes r i j order)) es, after_path r i j order⟩

/-- The AG ancestor theorem now returns a labelled path on the real S8S10
    redex with the same two physical boundary ports and the same contexts.
    Both orientations of fan COMM and both syntax copies are covered. -/
theorem copy_ancestor (r : Rule) (acts : r ≠ .ann ∧ r ≠ .beta) (i j : Nat) (order : i < j)
    {u v : (r.schema i j order).Frontier}
    (p : LocalPath (r.schema i j order).right.net u v a b) :
    ∃ old : LocalPath (r.schema i j order).left u v a b,
      Labelled (lhs r) (beforeLevel r i j order) (old.edges.map (r.before i j order)) a b ∧
      Labelled (rhs r) (afterLevel r i j) (p.edges.map (r.after i j order)) a b := by
  have ancestor : Nonempty (LocalPath (r.schema i j order).left u v a b) := by
    cases r <;> first | exact (acts.1 rfl).elim | exact (acts.2 rfl).elim
                      | exact fanAction_local_ancestor _ i j order u v a b p
  obtain ⟨old⟩ := ancestor
  exact ⟨old, before_path _ _ _ _ old.labeling, after_path _ _ _ _ p.labeling⟩

/-- A path supplied in physical coordinates only. The last wire arrives at
    the exit pin. Every listed segment leaves from a declared native port. -/
structure Route (r : Rule) (g : Net Tag) (level : Nat → Nat) (entry exit : Endpoint) (a b : Context) where
  edges : List Endpoint
  declared : ∀ e ∈ edges, e ∈ physicalPorts r g
  firstPort : edges.head? = some entry
  lastPort : edges.getLast? = Readback.mate g exit
  labels : Labelled g level edges a b

private theorem lift_ports {E : Type} (map : E → Endpoint) (xs : List E) (ports route : List Endpoint)
    (allPorts : (xs.map map).Perm ports) (declared : ∀ e ∈ route, e ∈ ports) :
    ∃ es : List E, es.map map = route := by
  induction route with
  | nil => exact ⟨[],rfl⟩
  | cons e rest ih =>
    obtain ⟨old,_,image⟩ := List.mem_map.mp (allPorts.mem_iff.mpr (declared e (by simp)))
    obtain ⟨es,lifted⟩ := ih (fun f mem => declared f (by simp [mem]))
    exact ⟨old :: es,by simp [image,lifted]⟩

private theorem unmap {map : α → Endpoint} (inj : Function.Injective map)
    {x : Option α} (h : x.map map = some (map y)) : x = some y := by
  obtain ⟨z,found,same⟩ := Option.map_eq_some_iff.mp h
  exact inj same ▸ found

/-- Start with any actual labelled route on the native COMM or copying grid.
    Its ancestor on the old native pair has the very same boundary pins and
    contexts. No classical witness for the incoming route is assumed. -/
theorem native_ancestor (r : Rule) (acts : r ≠ .ann ∧ r ≠ .beta) (i j : Nat) (order : i < j)
    (u v : (r.schema i j order).Frontier) (a b : Context)
    (path : Route r (rhs r) (afterLevel r i j)
      (r.after i j order (.inr (.inl u))) (r.after i j order (.inr (.inl v))) a b) :
    Nonempty (Route r (lhs r) (beforeLevel r i j order)
      (r.after i j order (.inr (.inl u))) (r.after i j order (.inr (.inl v))) a b) := by
  obtain ⟨_,inj,before,after⟩ := exact_ports r i j order
  obtain ⟨es,image⟩ := lift_ports _ _ _ path.edges after path.declared
  have start := path.firstPort
  rw [← image, List.head?_map] at start
  have endWire (e) : Readback.mate (rhs r) (r.after i j order e) =
      some (r.after i j order ((r.schema i j order).right.net.wire e)) := by
    simpa only [built, Option.bind_some] using after_wire r i j order e
  have last := path.lastPort
  rw [← image, List.getLast?_map, endWire] at last
  have seen := ((paths_iff r i j order a b).2 es).mp (image ▸ path.labels)
  let typed : LocalPath (r.schema i j order).right.net u v a b :=
    ⟨es, unmap inj start, unmap inj last, seen⟩
  obtain ⟨old,labels,_⟩ := copy_ancestor r acts i j order typed
  refine ⟨⟨old.edges.map (r.before i j order), ?_, ?_, ?_, labels⟩⟩
  · intro e mem
    obtain ⟨point,_,rfl⟩ := List.mem_map.mp mem
    exact before.mem_iff.mp (List.mem_map.mpr ⟨point,Lamping.Graph.FiniteNames.complete _,rfl⟩)
  · rw [List.head?_map, old.start]
    exact congrArg some (frontier r i j order u)
  · rw [← frontier r i j order v, List.getLast?_map, old.finish]
    exact (before_wire r i j order (.inr (.inl v))).symm

end S8S10.NativeClassicalPaths
