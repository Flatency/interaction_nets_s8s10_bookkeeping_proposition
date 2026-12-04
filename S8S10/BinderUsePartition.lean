import S8S10.BuilderPorts
import S8S10.BindTreePorts

namespace S8S10.Compiler.BinderUsePartition

/-- A leaf may carry its source occurrence as well as the physical sink.
    Only the sink projection is supplied to the executable compiler. -/
inductive Tree (α : Type) where
  | erase (id : Nat)
  | leaf (use : α)
  | fork (id : Nat) (left right : Tree α)
  deriving Repr, DecidableEq

def Tree.uses : Tree α → List α
  | .erase _ => []
  | .leaf x => [x]
  | .fork _ l r => l.uses ++ r.uses

/-- Nodes and wires are in the builder's (reverse allocation) order. -/
def Tree.nodes : Tree α → List (Nat × Tag)
  | .erase id => [(id,.eraNeg)]
  | .leaf _ => []
  | .fork id l r => r.nodes ++ l.nodes ++ [(id,.dupNeg)]

def Tree.target (socket : α → Endpoint) : Tree α → Endpoint
  | .erase id | .fork id _ _ => .port id 0
  | .leaf x => socket x

def Tree.wires (socket : α → Endpoint) : Tree α → Endpoint → List Wire
  | .erase id, src => [(src,.port id 0)]
  | .leaf x, src => [(src,socket x)]
  | .fork id l r, src => r.wires socket (.port id 2) ++ l.wires socket (.port id 1) ++ [(src,.port id 0)]

private def Tree.build (socket : α → Endpoint) (s : Builder) (src : Endpoint) (t : Tree α) : Builder :=
  ⟨s.next + t.nodes.length,t.nodes ++ s.nodes,t.wires socket src ++ s.wires⟩

private def planAux : (fuel start : Nat) → (xs : List α) → xs.length ≤ fuel → Tree α
  | _,start,[],_ => .erase start
  | _,_,[x],_ => .leaf x
  | fuel+1,start,a :: b :: rest,h =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    have leftBound : (xs.take mid).length ≤ fuel := by simp [xs,mid] at h ⊢; omega
    have rightBound : (xs.drop mid).length ≤ fuel := by simp [xs,mid] at h ⊢; omega
    let left := planAux fuel (start+1) (xs.take mid) leftBound
    .fork start left (planAux fuel (start+1+left.nodes.length) (xs.drop mid) rightBound)

def layout (start : Nat) (xs : List α) := planAux xs.length start xs (Nat.le_refl _)

private theorem build_aux (socket : α → Endpoint) (fuel : Nat) (s : Builder) (src : Endpoint)
    (xs : List α) (h : xs.length ≤ fuel) :
    bindTreeAux fuel s src (xs.map socket) (by simpa using h) = (planAux fuel s.next xs h).build socket s src := by
  induction fuel generalizing s src xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [planAux,bindTreeAux,Tree.build,Tree.nodes,Tree.wires,Builder.link]
      | cons b rest =>
        let xs := a :: b :: rest
        let mid := xs.length / 2
        have hl : (xs.take mid).length ≤ fuel := by simp [xs,mid] at h ⊢; omega
        have hr : (xs.drop mid).length ≤ fuel := by simp [xs,mid] at h ⊢; omega
        let s' := (s.cell .dupNeg).link src (.port s.next 0)
        let l := planAux fuel (s.next+1) (xs.take mid) hl
        let r := planAux fuel (s.next+1+l.nodes.length) (xs.drop mid) hr
        simp only [List.map_cons,bindTreeAux,List.length_cons,List.length_map,planAux]
        have subBuild (st : Builder) (port : Endpoint) (part : List α) (small : part.length ≤ fuel)
            (ys : List Endpoint) (same : ys = part.map socket) (hb : ys.length ≤ fuel) :
            bindTreeAux fuel st port ys hb = (planAux fuel st.next part small).build socket st port := by
          subst ys
          exact ih st port part small
        have hl' : ((xs.map socket).take mid).length ≤ fuel := by simpa only [List.length_take,List.length_map] using hl
        have hr' : ((xs.map socket).drop mid).length ≤ fuel := by simpa only [List.length_drop,List.length_map] using hr
        change bindTreeAux fuel (bindTreeAux fuel s' (.port s.next 1) ((xs.map socket).take mid) hl')
          (.port s.next 2) ((xs.map socket).drop mid) hr' = (Tree.fork s.next l r).build socket s src
        rw [subBuild s' (.port s.next 1) (xs.take mid) hl _ (List.map_take ..).symm _,
            subBuild _ (.port s.next 2) (xs.drop mid) hr _ (List.map_drop ..).symm _]
        change r.build socket (l.build socket s' (.port s.next 1)) (.port s.next 2) =
          (Tree.fork s.next l r).build socket s src
        simp [Tree.build,Tree.nodes,Tree.wires,s',Builder.cell,Builder.link,List.append_assoc]
        omega

/-- The computed layout accounts for every newly allocated node and every
    new wire, leaving the original two builder lists as exact suffixes. -/
theorem build_layout (socket : α → Endpoint) (s : Builder) (src : Endpoint) (xs : List α) :
    let t := layout s.next xs
    let out := bindTree s src (xs.map socket)
    out.next = s.next + t.nodes.length ∧ out.nodes = t.nodes ++ s.nodes ∧
      out.wires = t.wires socket src ++ s.wires := by
  unfold bindTree
  simp only [List.length_map]
  rw [build_aux socket xs.length s src xs (Nat.le_refl _)]
  exact ⟨rfl,rfl,rfl⟩

/-- Every fork is split at the midpoint of its own ordered segment. -/
def Tree.Balanced : Tree α → Prop
  | .erase _ | .leaf _ => True
  | .fork _ l r => 0 < l.uses.length ∧ 0 < r.uses.length ∧
      l.uses.length = (l.uses.length + r.uses.length) / 2 ∧ l.Balanced ∧ r.Balanced

private theorem plan_spec (fuel start : Nat) (xs : List α) (h : xs.length ≤ fuel) :
    let t := planAux fuel start xs h
    t.uses = xs ∧ t.Balanced ∧ (t.nodes.map Prod.fst).reverse = List.range' start t.nodes.length := by
  induction fuel generalizing start xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact ⟨rfl,trivial,rfl⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨rfl,trivial,rfl⟩
    | cons x tail =>
      cases tail with
      | nil => exact ⟨rfl,trivial,rfl⟩
      | cons y rest =>
        let xs := x :: y :: rest
        let mid := xs.length / 2
        have hl : (xs.take mid).length ≤ fuel := by simp [xs,mid] at h ⊢; omega
        have hr : (xs.drop mid).length ≤ fuel := by simp [xs,mid] at h ⊢; omega
        let l := planAux fuel (start+1) (xs.take mid) hl
        let r := planAux fuel (start+1+l.nodes.length) (xs.drop mid) hr
        obtain ⟨(leavesL : l.uses = _),(balL : l.Balanced),(idsL : (l.nodes.map Prod.fst).reverse = _)⟩ :=
          ih (start+1) (xs.take mid) hl
        obtain ⟨(leavesR : r.uses = _),(balR : r.Balanced),(idsR : (r.nodes.map Prod.fst).reverse = _)⟩ :=
          ih (start+1+l.nodes.length) (xs.drop mid) hr
        change l.uses ++ r.uses = xs ∧ (Tree.fork start l r).Balanced ∧ _
        refine ⟨by rw [leavesL,leavesR,List.take_append_drop],⟨?_,?_,?_,balL,balR⟩,?_⟩
        · rw [leavesL]; simp [xs,mid]; omega
        · rw [leavesR]; simp [xs,mid]; omega
        · rw [leavesL,leavesR]; simp [xs,mid]; omega
        · change (((Tree.fork start l r).nodes.map Prod.fst).reverse) = List.range' start (Tree.fork start l r).nodes.length
          simp only [Tree.nodes,List.map_append,List.reverse_append,List.map_cons,List.map_nil,List.reverse_cons,
            List.reverse_nil,List.nil_append,List.singleton_append,List.length_append,List.length_singleton,idsL,idsR]
          rw [List.range'_append_1,Nat.add_comm r.nodes.length l.nodes.length,List.range'_succ]

theorem layout_spec (start : Nat) (xs : List α) :
    let t := layout start xs
    t.uses = xs ∧ t.Balanced ∧ (t.nodes.map Prod.fst).reverse = List.range' start t.nodes.length :=
  plan_spec xs.length start xs (Nat.le_refl _)

/-- Find the two child subtrees by their physical producer, including forks
    strictly inside the binder tree. -/
def Tree.find (id : Nat) : Tree α → Option (Tree α × Tree α)
  | .erase _ | .leaf _ => none
  | .fork n l r => if n = id then some (l,r) else (l.find id).orElse fun _ => r.find id

private theorem find_allocated {id : Nat} (mem : (id,.dupNeg) ∈ t.nodes) : ∃ l r, Tree.find id t = some (l,r) := by
  induction t with
  | erase => simp [Tree.nodes] at mem
  | leaf => simp [Tree.nodes] at mem
  | fork n l r hl hr =>
    by_cases same : n = id
    · exact ⟨l,r,by simp [Tree.find,same]⟩
    · simp only [Tree.find,if_neg same]
      cases hit : l.find id with
      | some pair => exact ⟨pair.1,pair.2,rfl⟩
      | none =>
        rcases List.mem_append.mp mem with either | singleton
        · rcases List.mem_append.mp either with inR | inL
          · exact hr inR
          · obtain ⟨_,_,has⟩ := hl inL
            simp [hit] at has
        · obtain eq := List.mem_singleton.mp singleton
          exact False.elim (same (congrArg Prod.fst eq).symm)

private theorem root_wire (t : Tree α) (socket : α → Endpoint) (src : Endpoint) :
    (src,t.target socket) ∈ t.wires socket src := by cases t <;> simp [Tree.target,Tree.wires]

structure ForkEvidence (socket : α → Endpoint) (src : Endpoint) (whole : Tree α)
    (id : Nat) (l r : Tree α) : Prop where
  interval : ∃ before after, whole.uses = before ++ (l.uses ++ r.uses) ++ after
  halves : (Tree.fork id l r).Balanced
  leftWire : (.port id 1,l.target socket) ∈ whole.wires socket src
  rightWire : (.port id 2,r.target socket) ∈ whole.wires socket src
  leftNodes : ∀ n ∈ l.nodes, n ∈ whole.nodes
  rightNodes : ∀ n ∈ r.nodes, n ∈ whole.nodes

private theorem find_evidence {id : Nat} (socket : α → Endpoint) (src : Endpoint) (bal : t.Balanced)
    (hit : Tree.find id t = some (l,r)) : ForkEvidence socket src t id l r := by
  induction t generalizing src with
  | erase => cases hit
  | leaf => cases hit
  | fork n a b ia ib =>
    by_cases same : n = id
    · subst id
      simp [Tree.find] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨⟨[],[],by simp [Tree.uses]⟩,bal,
        by simp [Tree.wires,root_wire],by simp [Tree.wires,root_wire],
        by intro x hx; simp [Tree.nodes,hx],by intro x hx; simp [Tree.nodes,hx]⟩
    · simp only [Tree.find,if_neg same] at hit
      cases ha : a.find id with
      | none =>
        have eq : b.find id = some (l,r) := by simpa [ha] using hit
        obtain ⟨⟨pre,post,eq⟩,halves,wl,wr,nl,nr⟩ := ib (.port n 2) bal.2.2.2.2 eq
        refine ⟨⟨a.uses ++ pre,post,by simp [Tree.uses,eq,List.append_assoc]⟩,halves,?_,?_,?_,?_⟩
        · simp [Tree.wires,wl]
        · simp [Tree.wires,wr]
        · intro x hx; simp [Tree.nodes,nl x hx]
        · intro x hx; simp [Tree.nodes,nr x hx]
      | some pair =>
        obtain rfl : pair = (l,r) := by simpa [ha] using hit
        obtain ⟨⟨pre,post,eq⟩,halves,wl,wr,nl,nr⟩ := ia (.port n 1) bal.2.2.2.1 ha
        refine ⟨⟨pre,post ++ b.uses,by simp [Tree.uses,eq,List.append_assoc]⟩,halves,?_,?_,?_,?_⟩
        · simp [Tree.wires,wl]
        · simp [Tree.wires,wr]
        · intro x hx; simp [Tree.nodes,nl x hx]
        · intro x hx; simp [Tree.nodes,nr x hx]

/-- Read just the prefix newly prepended to the builder during this call. -/
def allocated (before after : Builder) := after.nodes.take (after.nodes.length - before.nodes.length)

theorem allocated_eq (socket : α → Endpoint) (s : Builder) (src : Endpoint) (xs : List α) :
    allocated s (bindTree s src (xs.map socket)) = (layout s.next xs).nodes := by
  simp [allocated,(build_layout socket s src xs).2.1]

/-- A nonempty child either has one use wired directly to its sink, or
    contains another allocated fork and is entered at that fork's principal. -/
inductive Child (socket : α → Endpoint) (out : Builder) : List α → Endpoint → Prop where
  | sink (x) : Child socket out [x] (socket x)
  | fork (n) (many : 2 ≤ xs.length) (present : (n,.dupNeg) ∈ out.nodes) : Child socket out xs (.port n 0)

private theorem child_kind (socket : α → Endpoint) (out : Builder) (t : Tree α) (positive : 0 < t.uses.length)
    (bal : t.Balanced) (nodes : ∀ x ∈ t.nodes, x ∈ out.nodes) : Child socket out t.uses (t.target socket) := by
  cases t with
  | erase => exact False.elim (Nat.not_lt_zero _ positive)
  | leaf x => exact .sink x
  | fork n a b =>
    refine .fork n ?_ (nodes _ (by simp [Tree.nodes]))
    have left := bal.1
    have right := bal.2.1
    change 2 ≤ (a.uses ++ b.uses).length
    rw [List.length_append]
    omega

/-- The witnesses are ordered lists of original uses. Repeated values in an
    arbitrary input still occupy disjoint positions in the displayed split. -/
structure PhysicalSplit (socket : α → Endpoint) (out : Builder) (xs : List α)
    (id : Nat) (l r : Tree α) : Prop where
  interval : ∃ before after, xs = before ++ (l.uses ++ r.uses) ++ after
  nonemptyLeft : 0 < l.uses.length
  nonemptyRight : 0 < r.uses.length
  midpoint : l.uses.length = (l.uses.length + r.uses.length) / 2
  present : (id,.dupNeg) ∈ out.nodes
  leftWire : (.port id 1,l.target socket) ∈ out.wires
  rightWire : (.port id 2,r.target socket) ∈ out.wires
  leftChild : Child socket out l.uses (l.target socket)
  rightChild : Child socket out r.uses (r.target socket)
  childrenBalanced : l.Balanced ∧ r.Balanced

/-- The full newly allocated node list determines which forks are covered.
    The queried fork can be at any depth. Its two branch destinations and
    the original occurrence intervals are computed from a single layout. -/
theorem fork_at (socket : α → Endpoint) (s : Builder) (src : Endpoint) (xs : List α) (id : Nat)
    (born : (id,.dupNeg) ∈ allocated s (bindTree s src (xs.map socket))) :
    ∃ l r, (layout s.next xs).find id = some (l,r) ∧
      PhysicalSplit socket (bindTree s src (xs.map socket)) xs id l r := by
  rw [allocated_eq] at born
  obtain ⟨l,r,hit⟩ := find_allocated born
  obtain ⟨observed,bal,_⟩ := layout_spec s.next xs
  obtain ⟨_,ns,ws⟩ := build_layout socket s src xs
  obtain ⟨segment,halves,wl,wr,nl,nr⟩ := find_evidence socket src bal hit
  rw [observed] at segment
  have known {x} (mem : x ∈ (layout s.next xs).nodes) : x ∈ (bindTree s src (xs.map socket)).nodes := by
    rw [ns]
    exact List.mem_append_left _ mem
  refine ⟨l,r,hit,segment,halves.1,halves.2.1,halves.2.2.1,known born,?_,?_,
    child_kind socket _ l halves.1 halves.2.2.2.1 (fun x hx => known (nl x hx)),
    child_kind socket _ r halves.2.1 halves.2.2.2.2 (fun x hx => known (nr x hx)),halves.2.2.2⟩
  · rw [ws]; exact List.mem_append_left _ wl
  · rw [ws]; exact List.mem_append_left _ wr

private theorem disjoint_of_interval {xs pre left right post : List α}
    (eq : xs = pre ++ (left ++ right) ++ post) (hn : xs.Nodup) : ∀ x ∈ left, x ∉ right := by
  subst xs
  have separate := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1).2.2
  exact fun x hx hy => separate x hx x hy rfl

theorem PhysicalSplit.disjoint_uses {id : Nat} (h : PhysicalSplit socket out xs id l r) (hn : xs.Nodup) :
    ∀ x ∈ l.uses, x ∉ r.uses := by
  obtain ⟨_,_,eq⟩ := h.interval
  exact disjoint_of_interval eq hn

theorem PhysicalSplit.disjoint_by {id : Nat} {socket : α → Endpoint} (h : PhysicalSplit socket out xs id l r)
    (key : α → β) (hn : (xs.map key).Nodup) : ∀ e ∈ l.uses.map key, e ∉ r.uses.map key := by
  obtain ⟨_,_,eq⟩ := h.interval
  have split := congrArg (List.map key) eq
  simp only [List.map_append] at split
  exact disjoint_of_interval split hn

theorem PhysicalSplit.disjoint_sinks {id : Nat} (h : PhysicalSplit socket out xs id l r)
    (hn : (xs.map socket).Nodup) : ∀ e ∈ l.uses.map socket, e ∉ r.uses.map socket :=
  h.disjoint_by socket hn

/-- In the compiler's actual socket invariant, distinctness of physical
    sinks follows from linear wiring, even if decorations carry repeated data. -/
theorem PhysicalSplit.disjoint_of_partial {id : Nat} (h : PhysicalSplit socket out xs id l r)
    (pending : Partial s ((src,.pos) :: (negSockets (xs.map socket) ++ rest))) :
    ∀ e ∈ l.uses.map socket, e ∉ r.uses.map socket := by
  apply h.disjoint_sinks
  have holes := (List.nodup_append.mp (pending.partition.nodup_iff.mpr pending.ports)).2.1
  have tail := (List.nodup_cons.mp holes).2
  rw [List.map_append] at tail
  simpa [negSockets,List.map_map,Function.comp_def] using (List.nodup_append.mp tail).1

end S8S10.Compiler.BinderUsePartition
