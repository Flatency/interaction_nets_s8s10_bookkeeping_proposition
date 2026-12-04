import S8S10.ContractWirePath
import S8S10.ResidualAllocation

namespace S8S10.DisjointNativeReduction

open RepresentativeFire (PortsDeclared Declares Names)
open ContractWire ContractInventory
open FanNativeWires (Cong pack)

variable {g h : Net α} {sig : Signature α} {i j : Nat} {a b : α}

/-- Components are put in one table after choosing disjoint node addresses.
    The boundary belongs to the rooted component when the other component is closed. -/
def beside (g h : Net α) : Net α := ⟨g.nodes ++ h.nodes,g.wires ++ h.wires⟩

def Separate (g h : Net α) : Prop :=
  ∀ ⦃i a b⦄, (i,a) ∈ g.nodes → (i,b) ∈ h.nodes → False

theorem Separate.symm (sep : Separate g h) : Separate h g :=
  fun _ _ _ a b => sep b a

theorem beside_swap (g h : Net α) : graphOf (beside g h) = graphOf (beside h g) :=
  Quot.sound (.order List.perm_append_comm List.perm_append_comm)

theorem wire_beside (g h : Net α) (e d : Endpoint) :
    (beside g h).HasWire e d ↔ g.HasWire e d ∨ h.HasWire e d := by
  simp only [Net.HasWire,beside,List.mem_append]
  grind

private theorem wire_declared (hg : PortsDeclared g) (w : g.HasWire e d) :
    Declares g e ∧ Declares g d := w.elim (hg (e,d)) (fun m => (hg (d,e) m).symm)

private theorem active_subset (into : ∀ v ∈ g.nodes, v ∈ h.nodes)
    (wire : ∀ u v, g.HasWire u v → h.HasWire u v) (step : ActiveAt sig g i j a b) :
    ActiveAt sig h i j a b :=
  ⟨step.1,into _ step.2.1,into _ step.2.2.1,step.2.2.2.1,step.2.2.2.2.1,wire _ _ step.2.2.2.2.2⟩

/-- Even with both components active, the endpoints of each individual principal pair
    must come from the same component. Labels and addresses of the pair are retained. -/
theorem active_beside (sep : Separate g h) (dg : PortsDeclared g) (dh : PortsDeclared h) :
    ActiveAt sig (beside g h) i j a b ↔ ActiveAt sig g i j a b ∨ ActiveAt sig h i j a b := by
  constructor
  · rintro ⟨ne,ai,bj,pa,pb,edge⟩
    rcases (wire_beside ..).mp edge with w|w
    · obtain ⟨⟨_,gi⟩,⟨_,gj⟩⟩ := wire_declared dg w
      exact .inl ⟨ne,(List.mem_append.mp ai).resolve_right (sep gi),
        (List.mem_append.mp bj).resolve_right (sep gj),pa,pb,w⟩
    · obtain ⟨⟨_,hi⟩,⟨_,hj⟩⟩ := wire_declared dh w
      exact .inr ⟨ne,(List.mem_append.mp ai).resolve_left (fun m => sep m hi),
        (List.mem_append.mp bj).resolve_left (fun m => sep m hj),pa,pb,w⟩
  · rintro (l|r)
    · exact active_subset (fun _ k => List.mem_append_left _ k)
        (fun _ _ w => (wire_beside ..).mpr (.inl w)) l
    · exact active_subset (fun _ k => List.mem_append_right _ k)
        (fun _ _ w => (wire_beside ..).mpr (.inr w)) r

/-- No endpoint in a well-formed empty-boundary component can be a root or any other pin. -/
theorem no_pin {h : Net α} (empty : h.WellFormed sig []) (k : Nat) (d : Endpoint) :
    ¬ h.HasWire (.pin k) d := by
  intro w
  have hit := (declared_ends empty).mem_iff.mp (FanNativeWires.end_of_wire w)
  rw [keys] at hit
  simp only [pins,List.length_nil,List.range_zero,List.map_nil,List.nil_append] at hit
  obtain ⟨⟨n,t⟩,_,row⟩ := List.mem_flatMap.mp hit
  obtain ⟨j,_,no⟩ := List.mem_map.mp row
  cases no

private def outer (w : Wire) : Link := (.outer w.1,.outer w.2)

private theorem frame_other (h : Net α) (dh : PortsDeclared h)
    (apart : ∀ n t, (n,t) ∈ h.nodes → n ≠ i ∧ n ≠ j) :
    frame h i j width = h.wires.map outer := by
  have keep (e : Endpoint) (d : Declares h e) : oldEnd i j width e = some (.outer e) := by
    cases e with
    | pin => rfl
    | port n s =>
      obtain ⟨t,mem⟩ := d
      simp [oldEnd,(apart n t mem).1,(apart n t mem).2]
  unfold frame
  suffices aux : ∀ ws : List Wire, (∀ w ∈ ws, Declares h w.1 ∧ Declares h w.2) →
      ws.filterMap (both (oldEnd i j width)) = ws.map outer from aux _ dh
  intro ws
  induction ws with
  | nil => intros; rfl
  | cons w tail ih =>
    intro dec
    obtain ⟨l,r⟩ := dec w (.head _)
    simp [both,keep _ l,keep _ r,outer,ih (fun v m => dec v (.tail _ m))]

private theorem leave_outer (es : List Wire) : (es.map outer).filterMap leave = es := by
  induction es with
  | nil => rfl
  | cons a l ih => simpa only [List.map_cons,List.filterMap_cons,outer,leave] using congrArg (a :: ·) ih

private theorem fold_outer (ks : List Nat) (xs : List Link) (es : List Wire) :
    ks.foldl (fun ws k => suppress k ws) (xs ++ es.map outer) =
      ks.foldl (fun ws k => suppress k ws) xs ++ es.map outer := by
  have free : Connectivity.Avoids (es.map outer) ks := by
    intro w mem k _
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨Joint.noConfusion,Joint.noConfusion⟩
  simpa using (Connectivity.staged_eq (ws := xs) ks [] free).symm

/-- With the same fresh base, concrete gluing changes only the active component;
    every wire, including boundary-free garbage, is kept in the other component. -/
theorem contract_beside_same_base (sep : Separate g h) (dh : PortsDeclared h)
    (act : ActiveAt sig g i j a b) (base : (beside g h).nextId = g.nextId) (rhs : Net α) :
    graphOf (contract sig (beside g h) i j a b rhs) =
      graphOf (beside (contract sig g i j a b rhs) h) := by
  have away (n : Nat) (t : α) (m : (n,t) ∈ h.nodes) : n ≠ i ∧ n ≠ j :=
    ⟨fun eq => sep act.2.1 (eq ▸ m),fun eq => sep act.2.2.1 (eq ▸ m)⟩
  let f := frame g i j (sig.aux a).length
  let p := patch g.nextId rhs
  let x := h.wires.map outer
  let ks := List.range ((sig.aux a).length + (sig.aux b).length)
  let run (ws : List Link) := ks.foldl (fun es k => suppress k es) ws
  have order : ((f ++ x) ++ p).Perm ((f ++ p) ++ x) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := x) (l₂ := p)).append_left f
  have glued := ContractPresentation.leave_graph (residents i j g ++ freshNodes g.nextId rhs ++ h.nodes) []
    (FanNativeWires.fold_cong (order.map pack) ks)
  have unchanged : h.nodes.filter (fun n => n.1 != i && n.1 != j) = h.nodes :=
    List.filter_eq_self.mpr (fun ⟨n,t⟩ m => by simp [(away n t m).1,(away n t m).2])
  have frameEq : frame (beside g h) i j (sig.aux a).length = f ++ x := by
    change (g.wires ++ h.wires).filterMap _ = _ ++ _
    rw [List.filterMap_append]
    exact congrArg (f ++ ·) (frame_other h dh away)
  have ns : (residents i j (beside g h) ++ freshNodes g.nextId rhs).Perm
      (residents i j g ++ freshNodes g.nextId rhs ++ h.nodes) := by
    simp only [residents,beside,List.filter_append,unchanged,List.append_assoc]
    exact List.perm_append_comm.append_left _
  change graphOf ⟨residents i j (beside g h) ++ freshNodes (beside g h).nextId rhs,
    (run (frame (beside g h) i j (sig.aux a).length ++ patch (beside g h).nextId rhs)).filterMap leave⟩ =
    graphOf ⟨(residents i j g ++ freshNodes g.nextId rhs) ++ h.nodes,
      (run (f ++ p)).filterMap leave ++ h.wires⟩
  rw [base,frameEq]
  apply (Quot.sound (Presentation.order (g := ⟨residents i j (beside g h) ++ freshNodes g.nextId rhs,
    (run ((f ++ x) ++ p)).filterMap leave⟩) (h := ⟨residents i j g ++ freshNodes g.nextId rhs ++ h.nodes,
    (run ((f ++ x) ++ p)).filterMap leave⟩) ns .rfl)).trans
  simpa only [List.nil_append,fold_outer,List.filterMap_append,leave_outer,run,x] using glued

private def next (ns : List (Nat × α)) := (Net.mk ns []).nextId

private theorem next_beside (g h : Net α) : (beside g h).nextId = max g.nextId h.nextId := by
  change next (g.nodes ++ h.nodes) = max (next g.nodes) (next h.nodes)
  have cons (row : Nat × α) (ys : List (Nat × α)) : next (row::ys) = max (row.1+1) (next ys) := by
    cases row; rfl
  induction g.nodes with
  | nil => change next h.nodes = max 0 (next h.nodes); simp
  | cons row rest ih => simp only [List.cons_append,cons,ih,Nat.max_assoc]

theorem beside_declared (dg : PortsDeclared g) (dh : PortsDeclared h) : PortsDeclared (beside g h) := by
  have inc {u : Net α} (nodes : ∀ n ∈ u.nodes, n ∈ (beside g h).nodes) (e : Endpoint)
      (de : Declares u e) : Declares (beside g h) e := by
    cases e with
    | pin => trivial
    | port n k => obtain ⟨t,m⟩ := de; exact ⟨t,nodes _ m⟩
  intro w mem
  rcases List.mem_append.mp mem with m|m
  · exact ⟨inc (fun _ k => List.mem_append_left _ k) _ (dg w m).1,
      inc (fun _ k => List.mem_append_left _ k) _ (dg w m).2⟩
  · exact ⟨inc (fun _ k => List.mem_append_right _ k) _ (dh w m).1,
      inc (fun _ k => List.mem_append_right _ k) _ (dh w m).2⟩

private theorem unchanged_net (f : Names) (decl : PortsDeclared h)
    (fixed : ∀ n t, (n,t) ∈ h.nodes → f.name n = n) : h.renameNodes f.name = h := by
  have endpoint (e : Endpoint) (seen : Declares h e) : renameEndpoint f.name e = e := by
    cases e with
    | pin => rfl
    | port n k => obtain ⟨t,m⟩ := seen; simp [renameEndpoint,fixed n t m]
  have nodeRows : (h.renameNodes f.name).nodes = h.nodes := by
    calc
      _ = h.nodes.map id := List.map_congr_left (by
        rintro ⟨n,t⟩ mem
        exact Prod.ext (fixed n t mem) rfl)
      _ = _ := List.map_id _
  have wireRows : (h.renameNodes f.name).wires = h.wires := by
    calc
      _ = h.wires.map id := List.map_congr_left (by
        intro w mem
        exact Prod.ext (endpoint _ (decl w mem).1) (endpoint _ (decl w mem).2))
      _ = _ := List.map_id _
  exact (Net.mk.injEq ..).mpr ⟨nodeRows,wireRows⟩

private theorem active_named (f : Names) (live : ActiveAt sig g i j a b) :
    ActiveAt sig (g.renameNodes f.name) (f.name i) (f.name j) a b := by
  obtain ⟨ne,ai,bj,pa,pb,w⟩ := live
  refine ⟨fun eq => ne (f.injective eq),List.mem_map.mpr ⟨_,ai,rfl⟩,List.mem_map.mpr ⟨_,bj,rfl⟩,pa,pb,?_⟩
  exact w.imp (fun mem => List.mem_map.mpr ⟨_,mem,rfl⟩) (fun mem => List.mem_map.mpr ⟨_,mem,rfl⟩)

/-- A native contraction can be performed on a single component while its neighbour stays
    literally fixed. Only the successor of the active component may require a different
    choice of fresh names. The witnesses retain disjoint IDs for the next interaction. -/
theorem contract_beside (sep : Separate g h) (dg : PortsDeclared g) (dh : PortsDeclared h)
    (act : ActiveAt sig g i j a b) (out : PortsDeclared rhs) :
    ∃ u : Net α, Separate u h ∧ PortsDeclared u ∧
      graphOf u = graphOf (contract sig g i j a b rhs) ∧
      graphOf (contract sig (beside g h) i j a b rhs) = graphOf (beside u h) := by
  let identity : Names := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  let f := identity.adjust i h.nextId
  have promoted : f.name i = h.nextId := identity.adjust_at i h.nextId
  have fixed (n : Nat) (t : α) (m : (n,t) ∈ h.nodes) : f.name n = n :=
    identity.adjust_away i h.nextId n (fun eq => sep act.2.1 (show (i,t) ∈ h.nodes from eq ▸ m))
      (Nat.ne_of_lt (h.lt_nextId_of_mem m))
  let v := g.renameNodes f.name
  have vb : (beside g h).renameNodes f.name = beside v h := by
    have both : (beside g h).renameNodes f.name = beside v (h.renameNodes f.name) := by
      simp only [Net.renameNodes,beside,List.map_append,v]
    rw [both,unchanged_net f dh fixed]
  have run := active_named f act
  have s : Separate v h := by
    intro n t z nmem hmem
    obtain ⟨⟨m,t'⟩,mem,eq⟩ := List.mem_map.mp nmem
    have hit : f.name m = n := congrArg Prod.fst eq
    exact sep mem (f.injective (hit.trans (fixed n z hmem).symm) ▸ hmem)
  have space : h.nextId < v.nextId := promoted ▸ v.lt_nextId_of_mem run.2.1
  have room : (beside v h).nextId = v.nextId := (next_beside v h).trans (Nat.max_eq_left (by omega))
  let u := contract sig v (f.name i) (f.name j) a b rhs
  refine ⟨u,?_,?_,RepresentativeFire.contract_rename sig g rhs f i j a b dg out act.2.1 act.2.2.1,?_⟩
  · intro n t z nu nh
    change (n,t) ∈ residents (f.name i) (f.name j) v ++ freshNodes v.nextId rhs at nu
    rcases List.mem_append.mp nu with live|newborn
    · exact s (List.mem_filter.mp live).1 nh
    · obtain ⟨⟨k,l⟩,_,eq⟩ := List.mem_map.mp newborn
      have en : v.nextId+k = n := congrArg Prod.fst eq
      have less := h.lt_nextId_of_mem nh
      omega
  · exact RepresentativeFire.contract_declared _ _ _ _ _ _ _
      (RepresentativeLift.declared_forward (.rename _ f.name f.undo f.left f.right) dg) out
  · calc
      _ = graphOf (contract sig ((beside g h).renameNodes f.name) (f.name i) (f.name j) a b rhs) :=
        (RepresentativeFire.contract_rename sig (beside g h) rhs f i j a b (beside_declared dg dh) out
          (List.mem_append_left _ act.2.1) (List.mem_append_left _ act.2.2.1)).symm
      _ = _ := vb ▸ contract_beside_same_base s dh run room rhs

end S8S10.DisjointNativeReduction
