import S8S10.ReachableNodeIds

namespace S8S10.ResidualAllocation

open RepresentativeFire (Names)

/-- Extend the positional matching of two finite lists of distinct natural
    numbers to a permutation on all names. No relation on unused names is
    required by a graph presentation. -/
theorem extend_names (xs : List β) (src dst : β → Nat)
    (hs : (xs.map src).Nodup) (hd : (xs.map dst).Nodup) :
    ∃ q : Names, ∀ x ∈ xs, q.name (src x) = dst x := by
  induction xs with
  | nil => exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨sf,st⟩ := List.nodup_cons.mp hs
    obtain ⟨df,dt⟩ := List.nodup_cons.mp hd
    obtain ⟨q,other⟩ := ih st dt
    refine ⟨q.adjust (q.name (src x)) (dst x),?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|live
    · exact q.adjust_at ..
    · have sx : src y ≠ src x := fun h => sf (h ▸ List.mem_map_of_mem (f := src) live)
      have dx : dst y ≠ dst x := fun h => df (h ▸ List.mem_map_of_mem (f := dst) live)
      rw [q.adjust_away _ _ _ (fun h => sx (q.injective h)) (by rwa [other y live])]
      exact other y live

structure PairPatch (α : Type) where
  pos : Nat
  neg : Nat
  positive : α
  negative : α
  rhs : Net α

def PairPatch.fire (p : PairPatch α) (sig : Signature α) (g : Net α) :=
  contract sig g p.pos p.neg p.positive p.negative p.rhs

def PairPatch.Enabled (p : PairPatch α) (sig : Signature α) (g : Net α) :=
  ActiveAt sig g p.pos p.neg p.positive p.negative

def PairPatch.Typed (p : PairPatch α) (sig : Signature α) :=
  ValidRHS sig p.positive p.negative p.rhs

private def PairPatch.keep (p : PairPatch α) (v : Nat × α) := v.1 != p.pos && v.1 != p.neg
private def born (base : Nat) (ns : List (Nat × α)) := ns.map fun v => (base + v.1,v.2)

private def survivors (g : Net α) (p q : PairPatch α) :=
  g.nodes.filter fun v => p.keep v && q.keep v

private theorem keep_born {q : PairPatch α} {g : Net α} (eq : q.Enabled sig g) (ns : List (Nat × α)) :
    (born g.nextId ns).filter q.keep = born g.nextId ns := by
  apply List.filter_eq_self.mpr
  rintro v live
  obtain ⟨⟨k,t⟩,_,rfl⟩ := List.mem_map.mp live
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (Ne.symm (g.fresh_disjoint eq.2.1 k)),
    bne_iff_ne.mpr (Ne.symm (g.fresh_disjoint eq.2.2.1 k))⟩

private theorem final_nodes {p q : PairPatch α} {g : Net α} (eq : q.Enabled sig g) :
    (q.fire sig (p.fire sig g)).nodes = survivors g p q ++
      born g.nextId p.rhs.nodes ++ born (p.fire sig g).nextId q.rhs.nodes := by
  change ((g.nodes.filter p.keep ++ born g.nextId p.rhs.nodes).filter q.keep ++ _) = _
  simp [survivors,List.filter_append,List.filter_filter,keep_born eq,Bool.and_comm]
  rfl

private inductive Origin where
  | resident (id : Nat)
  | first (offset : Nat)
  | second (offset : Nat)

private def layout (g : Net α) (p q : PairPatch α) : List (Origin × α) :=
  (survivors g p q).map (fun (n,t) => (.resident n,t)) ++
  p.rhs.nodes.map (fun (k,t) => (.first k,t)) ++ q.rhs.nodes.map (fun (k,t) => (.second k,t))

private def address (base₁ base₂ : Nat) : Origin → Nat
  | .resident i => i
  | .first k => base₁ + k
  | .second k => base₂ + k

private def realize (f : Origin → Nat) (x : Origin × α) := (f x.1,x.2)

private theorem read_layout (g : Net α) (p q : PairPatch α) (l r : Nat) :
    (layout g p q).map (realize (address l r)) =
      survivors g p q ++ born l p.rhs.nodes ++ born r q.rhs.nodes := by
  simp [layout,realize,address,born,List.map_map,Function.comp_def]

private theorem output_layout (ep : p.Enabled sig g) (eq : q.Enabled sig g) :
    (layout g p q).map (realize (address g.nextId (p.fire sig g).nextId)) =
      (q.fire sig (p.fire sig g)).nodes ∧
    ((layout g p q).map (realize (address (q.fire sig g).nextId g.nextId))).Perm
      (p.fire sig (q.fire sig g)).nodes := by
  rw [read_layout,read_layout,final_nodes eq,final_nodes ep]
  refine ⟨rfl,?_⟩
  have common : survivors g p q = survivors g q p := by simp [survivors,Bool.and_comm]
  rw [common,List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left _

/-- The final node table includes old survivors and precisely the declared
    outputs of both producers. Each output is identified by its local offset. -/
structure Alignment (sig : Signature α) (g : Net α) (p q : PairPatch α) (f : Names) : Prop where
  survivor : ∀ n t, (n,t) ∈ g.nodes → n ≠ p.pos → n ≠ p.neg → n ≠ q.pos → n ≠ q.neg → f.name n = n
  first : ∀ k t, (k,t) ∈ p.rhs.nodes → f.name (g.nextId+k) = (q.fire sig g).nextId+k
  second : ∀ k t, (k,t) ∈ q.rhs.nodes → f.name ((p.fire sig g).nextId+k) = g.nextId+k
  nodes : (((q.fire sig (p.fire sig g)).renameNodes f.name).nodes).Perm (p.fire sig (q.fire sig g)).nodes

theorem compare (sig : Signature α) (g : Net α) (p q : PairPatch α)
    (ep : p.Enabled sig g) (eq : q.Enabled sig g) (input : (g.nodes.map Prod.fst).Nodup)
    (pt : p.Typed sig) (qt : q.Typed sig) : ∃ f : Names, Alignment sig g p q f := by
  let xs := layout g p q
  let l := address g.nextId (p.fire sig g).nextId
  let r := address (q.fire sig g).nextId g.nextId
  have uniq (g : Net α) (p : PairPatch α) (old : (g.nodes.map Prod.fst).Nodup) (typed : p.Typed sig) :
      ((p.fire sig g).nodes.map Prod.fst).Nodup :=
    ReachableNodeIds.contract_nodup _ _ _ _ _ _ _ old (ReachableNodeIds.of_wellFormed typed)
  obtain ⟨left,right⟩ := output_layout ep eq
  have ul := uniq _ q (uniq g p input pt) qt
  have ur := uniq _ p (uniq g q input qt) pt
  rw [← left] at ul
  have both := (right.map Prod.fst).nodup_iff.mpr ur
  obtain ⟨f,matchAt⟩ := extend_names xs (fun x => l x.1) (fun x => r x.1)
    (by simpa only [List.map_map] using ul) (by simpa only [List.map_map] using both)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro n t mem hp hn hq hqn
    have kept : (n,t) ∈ survivors g p q := List.mem_filter.mpr ⟨mem,by simp [PairPatch.keep,hp,hn,hq,hqn]⟩
    exact matchAt (.resident n,t) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem kept)))
  · intro k t mem
    exact matchAt (.first k,t) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem)))
  · intro k t mem
    exact matchAt (.second k,t) (List.mem_append_right _ (List.mem_map_of_mem mem))
  · change ((q.fire sig (p.fire sig g)).nodes.map (fun v => (f.name v.1,v.2))).Perm _
    rw [← left,List.map_map]
    apply List.Perm.trans _ right
    apply List.Perm.of_eq
    apply List.map_inj_left.mpr
    intro x mem
    exact Prod.ext (matchAt x mem) rfl

end S8S10.ResidualAllocation
