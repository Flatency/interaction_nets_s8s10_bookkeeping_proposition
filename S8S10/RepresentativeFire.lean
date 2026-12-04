import S8S10.EnabledGraph

namespace S8S10.RepresentativeFire

/-- A graph step exposes the same pair of labels and patch in each representative.
    This conclusion retains the charge but does not identify the successor. -/
theorem local_patch {B : Machine R M} {g : Net (Cell R M)} (step : Fire B (graphOf g) c h) :
    ∃ i j a b, ∃ patch : Patch R M, ActiveAt (cellSignature R M) g i j a b ∧
      B.rule a b = some patch ∧ c = ⟨patch.commit, managerCount patch.rhs⟩ := by
  let accept (a b : Cell R M) := ∃ patch : Patch R M, B.rule a b = some patch ∧
    c = ⟨patch.commit, managerCount patch.rhs⟩
  have lift {v w : Graph (Cell R M)} (s : Fire B v c w) :
      GraphHasActive (cellSignature R M) accept v := by
    cases s with
    | fire enabled choice => exact ⟨_, _, _, _, enabled, _, choice, rfl⟩
  obtain ⟨i, j, a, b, ena, patch, choice, charge⟩ := lift step
  exact ⟨i, j, a, b, patch, ena, choice, charge⟩

structure Names where
  name : Nat → Nat
  undo : Nat → Nat
  left : ∀ i, undo (name i) = i
  right : ∀ i, name (undo i) = i

theorem Names.injective (e : Names) : Function.Injective e.name := by
  intro a b eq
  simpa only [e.left] using congrArg e.undo eq

private def exchange (x y k : Nat) := if k = x then y else if k = y then x else k

private theorem exchange_twice (x y k : Nat) : exchange x y (exchange x y k) = k := by
  unfold exchange
  grind

def Names.adjust (e : Names) (x y : Nat) : Names where
  name := exchange x y ∘ e.name
  undo := e.undo ∘ exchange x y
  left i := by simp [exchange_twice, e.left]
  right i := by simp [exchange_twice, e.right]

theorem Names.adjust_at (e : Names) (k y : Nat) :
    (e.adjust (e.name k) y).name k = y := by simp [Names.adjust,exchange]

theorem Names.adjust_away (e : Names) (x y k : Nat) (hx : e.name k ≠ x) (hy : e.name k ≠ y) :
    (e.adjust x y).name k = e.name k := by simp [Names.adjust,exchange,hx,hy]

/-- Extend an input renaming over any finite collection of RHS node offsets.
    The post-step renaming fixes the prescribed images of *all* input nodes, even
    if the two allocations start at different addresses. -/
theorem extend_allocation (g : Net α) (f : Names) (offsets : List Nat) :
    ∃ q : Names, (∀ i a, (i,a) ∈ g.nodes → q.name i = f.name i) ∧
      ∀ k ∈ offsets, q.name (g.nextId + k) = (g.renameNodes f.name).nextId + k := by
  let h := g.renameNodes f.name
  induction offsets with
  | nil => exact ⟨f, fun _ _ _ => rfl, by simp⟩
  | cons k ks ih =>
    obtain ⟨e, old, born⟩ := ih
    by_cases already : k ∈ ks
    · exact ⟨e, old, fun t mem => (List.mem_cons.mp mem).elim
        (fun eq => eq ▸ born k already) (born t)⟩
    let x := e.name (g.nextId + k)
    let y := h.nextId + k
    refine ⟨e.adjust x y, ?_, ?_⟩
    · intro i a mem
      have mx : e.name i ≠ x := fun eq => g.fresh_disjoint mem k (e.injective eq)
      have image : (f.name i, a) ∈ h.nodes := List.mem_map.mpr ⟨_, mem, rfl⟩
      have my : e.name i ≠ y := by rw [old i a mem]; exact h.fresh_disjoint image k
      simpa [Names.adjust, exchange, mx, my] using old i a mem
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | mt
      · simp [Names.adjust, exchange, x, y, h]
      · have ne : t ≠ k := fun eq => already (eq ▸ mt)
        have mx : e.name (g.nextId + t) ≠ x := fun eq => ne (Nat.add_left_cancel (e.injective eq))
        have my : e.name (g.nextId + t) ≠ y := by rw [born t mt]; exact fun eq => ne (Nat.add_left_cancel eq)
        simpa [Names.adjust, exchange, mx, my] using born t mt

open ContractWire

private def mapEnds (f : α → β) (e : α × α) := (f e.1, f e.2)

private def mapJoint (f : Nat → Nat) : Joint → Joint
  | .socket n => .socket n
  | .outer e => .outer (renameEndpoint f e)

private theorem remote_map (f : Nat → Nat) (k : Nat) (w : Link) :
    remote (.socket k) (mapEnds (mapJoint f) w) =
      (remote (.socket k) w).map (mapJoint f) := by
  obtain ⟨a,b⟩ := w
  cases a <;> cases b <;> simp [remote,mapEnds,mapJoint] <;> split <;> simp_all [mapJoint]

private theorem misses_map (f : Nat → Nat) (k : Nat) (w : Link) :
    misses (.socket k) (mapEnds (mapJoint f) w) = misses (.socket k) w := by
  obtain ⟨a,b⟩ := w
  cases a <;> cases b <;> rfl

private theorem suppress_map (f : Nat → Nat) (k : Nat) (ws : List Link) :
    suppress k (ws.map (mapEnds (mapJoint f))) = (suppress k ws).map (mapEnds (mapJoint f)) := by
  have r : (ws.map (mapEnds (mapJoint f))).filterMap (remote (.socket k)) =
      (ws.filterMap (remote (.socket k))).map (mapJoint f) := by
    simp only [List.filterMap_map,List.map_filterMap,Function.comp_def,remote_map]
  have m : (ws.map (mapEnds (mapJoint f))).filter (misses (.socket k)) =
      (ws.filter (misses (.socket k))).map (mapEnds (mapJoint f)) := by
    simp only [List.filter_map,Function.comp_def,misses_map]
  simp only [suppress,r,m]
  generalize ws.filterMap (remote (.socket k)) = rs
  cases rs with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => rfl
    | cons b tail => cases tail <;> rfl

private theorem fold_map (f : Nat → Nat) (ks : List Nat) (ws : List Link) :
    ks.foldl (fun es k => suppress k es) (ws.map (mapEnds (mapJoint f))) =
      (ks.foldl (fun es k => suppress k es) ws).map (mapEnds (mapJoint f)) := by
  induction ks generalizing ws with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl_cons,suppress_map,ih]

private theorem leave_map (f : Nat → Nat) (w : Link) :
    leave (mapEnds (mapJoint f) w) = (leave w).map (mapEnds (renameEndpoint f)) := by
  obtain ⟨u,v⟩ := w
  cases u <;> cases v <;> rfl

private theorem old_map (q : Names) (i j width : Nat) (e : Endpoint) :
    oldEnd (q.name i) (q.name j) width (renameEndpoint q.name e) =
      (oldEnd i j width e).map (mapJoint q.name) := by
  cases e with
  | pin => rfl
  | port n k =>
    by_cases ni : n = i <;> by_cases nj : n = j <;> by_cases z : k = 0 <;>
      simp_all [oldEnd,renameEndpoint,mapJoint,q.injective.eq_iff]

private theorem both_map (q : Names) (i j width : Nat) (w : Wire) :
    both (oldEnd (q.name i) (q.name j) width) (mapEnds (renameEndpoint q.name) w) =
      (both (oldEnd i j width) w).map (mapEnds (mapJoint q.name)) := by
  obtain ⟨u,v⟩ := w
  simp only [both,mapEnds,old_map]
  cases oldEnd i j width u <;> cases oldEnd i j width v <;> rfl

def Declares (g : Net α) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => ∃ a, (n,a) ∈ g.nodes

def PortsDeclared (g : Net α) : Prop :=
  ∀ w ∈ g.wires, Declares g w.1 ∧ Declares g w.2

private theorem lookup_declared {g : Net α} {sig : Signature α} {boundary : List Polarity}
    (found : (g.portList sig boundary).lookup e = some sign) : Declares g e := by
  have lookup_mem {xs : List (Endpoint × Polarity)} (hit : xs.lookup e = some sign) :
      (e,sign) ∈ xs := by
    induction xs with
    | nil => contradiction
    | cons head tail ih =>
      obtain ⟨k,v⟩ := head
      by_cases eq : e = k
      · subst k; simp at hit; simp [hit]
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at hit
        exact List.mem_cons_of_mem _ (ih hit)
  rcases List.mem_append.mp (lookup_mem found) with pin | obj
  · obtain ⟨⟨p,k⟩,_,eq⟩ := List.mem_map.mp pin
    cases eq
    trivial
  · obtain ⟨⟨n,t⟩,mem,socket⟩ := List.mem_flatMap.mp obj
    obtain ⟨⟨p,k⟩,_,eq⟩ := List.mem_map.mp socket
    cases eq
    exact ⟨t,mem⟩

theorem PortsDeclared.of_wellFormed {g : Net α} (wf : g.WellFormed sig boundary) :
    PortsDeclared g := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true] at wf
  rintro ⟨u,v⟩ wire
  have pol := List.all_eq_true.mp wf.2 (u,v) wire
  let ports := g.portList sig boundary
  change (match ports.lookup u, ports.lookup v with
    | some p, some q => p.flip == q
    | _,_ => false) = true at pol
  cases hu : ports.lookup u with
  | none => simp [hu] at pol
  | some p =>
    cases hv : ports.lookup v with
    | none => simp [hu,hv] at pol
    | some q => exact ⟨lookup_declared hu,lookup_declared hv⟩

private def renNode (f : Nat → Nat) (n : Nat × α) := (f n.1,n.2)
private def outsidePair (i j : Nat) (n : Nat × α) := n.1 != i && n.1 != j

private theorem map₂ (f : α → β → γ) {x x' y y'} (hx : x = x') (hy : y = y') :
    f x y = f x' y' := by cases hx; cases hy; rfl

private theorem new_map (rhs : Net α) (q : Names) (base target : Nat)
    (offset : ∀ n a, (n,a) ∈ rhs.nodes → q.name (base + n) = target + n)
    (e : Endpoint) (declared : Declares rhs e) :
    newEnd target e = mapJoint q.name (newEnd base e) := by
  cases e with
  | pin => rfl
  | port n k =>
    obtain ⟨a,ha⟩ := declared
    simp [newEnd,mapJoint,renameEndpoint,offset n a ha]

private theorem contract_map (sig : Signature α) (g rhs : Net α) (q : Names) (i j : Nat)
    (a b : α) (listed : PortsDeclared rhs)
    (offset : ∀ n t, (n,t) ∈ rhs.nodes →
      q.name (g.nextId + n) = (g.renameNodes q.name).nextId + n) :
    contract sig (g.renameNodes q.name) (q.name i) (q.name j) a b rhs =
      (contract sig g i j a b rhs).renameNodes q.name := by
  let h := g.renameNodes q.name
  let width := (sig.aux a).length
  let ks := List.range (width + (sig.aux b).length)
  have reside : (g.nodes.map (renNode q.name)).filter (outsidePair (q.name i) (q.name j)) =
      (g.nodes.filter (outsidePair i j)).map (renNode q.name) := by
    simp only [List.filter_map]
    congr 2
    funext p
    have test (m n : Nat) : (q.name m != q.name n) = (m != n) := by
      apply Bool.eq_iff_iff.mpr
      simp [q.injective.eq_iff]
    simp [outsidePair,renNode,test]
  have born : rhs.nodes.map (renNode (h.nextId + ·)) =
      (rhs.nodes.map (renNode (g.nextId + ·))).map (renNode q.name) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨n,t⟩ mem
    exact Prod.ext (offset n t mem).symm rfl
  let frame := g.wires.filterMap (both (oldEnd i j width))
  let patch := rhs.wires.map (mapEnds (newEnd g.nextId))
  have frame_eq : (g.wires.map (mapEnds (renameEndpoint q.name))).filterMap
      (both (oldEnd (q.name i) (q.name j) width)) = frame.map (mapEnds (mapJoint q.name)) := by
    simp only [frame,List.filterMap_map,List.map_filterMap,Function.comp_def,both_map]
  have patch_eq : rhs.wires.map (mapEnds (newEnd h.nextId)) = patch.map (mapEnds (mapJoint q.name)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro w mem
    obtain ⟨du,dv⟩ := listed w mem
    exact Prod.ext (new_map rhs q _ _ offset w.1 du) (new_map rhs q _ _ offset w.2 dv)
  apply map₂ Net.mk
  · change _ ++ _ = List.map (renNode q.name) (_ ++ _)
    rw [List.map_append]
    exact map₂ List.append reside born
  · change List.filterMap leave (ks.foldl (fun ws k => suppress k ws)
        (((g.wires.map (mapEnds (renameEndpoint q.name))).filterMap
          (both (oldEnd (q.name i) (q.name j) width))) ++
         rhs.wires.map (mapEnds (newEnd h.nextId)))) =
      ((ks.foldl _ (frame ++ patch)).filterMap leave).map (mapEnds (renameEndpoint q.name))
    rw [frame_eq,patch_eq,← List.map_append,fold_map,List.filterMap_map,List.map_filterMap]
    simp only [Function.comp_def,leave_map]

private theorem same_input (g : Net α) (listed : PortsDeclared g) (q f : Names)
    (old : ∀ n a, (n,a) ∈ g.nodes → q.name n = f.name n) :
    g.renameNodes q.name = g.renameNodes f.name := by
  have ep (e : Endpoint) (declared : Declares g e) :
      renameEndpoint q.name e = renameEndpoint f.name e := by
    cases e with
    | pin => rfl
    | port n k =>
      obtain ⟨a,ha⟩ := declared
      simp [renameEndpoint,old n a ha]
  apply map₂ Net.mk
  · apply List.map_congr_left
    rintro ⟨n,t⟩ mem
    exact Prod.ext (old n t mem) rfl
  · apply List.map_congr_left
    intro w mem
    exact Prod.ext (ep w.1 (listed w mem).1) (ep w.2 (listed w mem).2)

/-- A total renaming of the input may change the allocator's base. Nevertheless
    the complete contracted graphs agree, including every boundary wire. -/
theorem contract_rename (sig : Signature α) (g rhs : Net α) (f : Names) (i j : Nat)
    (a b : α) (input : PortsDeclared g) (output : PortsDeclared rhs)
    (ai : (i,a) ∈ g.nodes) (bj : (j,b) ∈ g.nodes) :
    graphOf (contract sig (g.renameNodes f.name) (f.name i) (f.name j) a b rhs) =
      graphOf (contract sig g i j a b rhs) := by
  obtain ⟨q,old,aligned⟩ := extend_allocation g f (rhs.nodes.map Prod.fst)
  have agree := same_input g input q f old
  have offset (n : Nat) (t : α) (mem : (n,t) ∈ rhs.nodes) :
      q.name (g.nextId+n) = (g.renameNodes q.name).nextId+n := by
    rw [agree]
    exact aligned n (List.mem_map.mpr ⟨_,mem,rfl⟩)
  rw [← agree,← old i a ai,← old j b bj,contract_map sig g rhs q i j a b output offset]
  exact (graphOf_rename _ q.name q.undo q.left q.right).symm

/-- Present an actual firing in a renamed input. Both steps use the same local
    patch and charge, and their target graphs agree. -/
theorem fire_rename {B : Machine R M} {g : Net (Cell R M)} (wf : PortsDeclared g)
    (f : Names) (active : ActiveAt (cellSignature R M) g i j a b) (choice : B.rule a b = some p) :
    ActiveAt (cellSignature R M) (g.renameNodes f.name) (f.name i) (f.name j) a b ∧
    graphOf (contract (cellSignature R M) (g.renameNodes f.name) (f.name i) (f.name j) a b p.rhs) =
      graphOf (contract (cellSignature R M) g i j a b p.rhs) ∧
    Fire B (graphOf (g.renameNodes f.name)) ⟨p.commit,managerCount p.rhs⟩
      (graphOf (contract (cellSignature R M) g i j a b p.rhs)) := by
  obtain ⟨ne,ma,mb,sa,sb,w⟩ := active
  have redex : ActiveAt (cellSignature R M) (g.renameNodes f.name) (f.name i) (f.name j) a b := by
    refine ⟨fun eq => ne (f.injective eq),List.mem_map.mpr ⟨_,ma,rfl⟩,
      List.mem_map.mpr ⟨_,mb,rfl⟩,sa,sb,?_⟩
    exact w.elim (fun uv => Or.inl (List.mem_map.mpr ⟨_,uv,rfl⟩))
      (fun vu => Or.inr (List.mem_map.mpr ⟨_,vu,rfl⟩))
  have target := contract_rename (cellSignature R M) g p.rhs f i j a b
    wf (.of_wellFormed (B.typed _ _ _ choice)) ma mb
  exact ⟨redex,target,target ▸ Fire.fire redex choice⟩

end S8S10.RepresentativeFire
