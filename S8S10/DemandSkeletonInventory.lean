import S8S10.DemandSkeletonCuts

namespace S8S10.DemandSkeletonInventory

open AffineAdminPatch (kept syntaxTag unary shapePreserving)
open DemandSkeletonCuts (parent ordinal residual names)

/-- The physical node at this ID contributes the given canonical syntax tag. -/
def Visible (g : Net Tag) (n : Nat) (t : Tag) : Prop :=
  ∃ s, (n,s) ∈ g.nodes ∧ unary s = false ∧ syntaxTag s = t

def Named (g : Net Tag) (name : Nat → Nat) : Prop :=
  ∀ {n m s t}, Visible g n s → Visible g m t → name n = name m → n = m

/-- Both graphs contain precisely the same named syntax nodes, each at a
    single physical address within its own graph. -/
structure Same (g : Net Tag) (name : Nat → Nat) (h : Net Tag) (name' : Nat → Nat) : Prop where
  left : Named g name
  right : Named h name'
  occurs : ∀ key t, (∃ n, Visible g n t ∧ name n = key) ↔ (∃ m, Visible h m t ∧ name' m = key)

theorem Same.trans (p : Same g name h nh) (q : Same h nh u nu) : Same g name u nu :=
  ⟨p.left,q.right,fun k t => (p.occurs k t).trans (q.occurs k t)⟩

theorem Same.forward (p : Same g name h nh) (v : Visible g n t) :
    ∃ m, Visible h m t ∧ nh m = name n ∧ ∀ q s, Visible h q s → nh q = name n → q = m := by
  obtain ⟨m,hm,eq⟩ := (p.occurs (name n) t).mp ⟨n,v,rfl⟩
  exact ⟨m,hm,eq,fun q s hq e => p.right hq hm (e.trans eq.symm)⟩

theorem Same.backward (p : Same g name h nh) (v : Visible h m t) :
    ∃ n, Visible g n t ∧ name n = nh m ∧ ∀ q s, Visible g q s → name q = nh m → q = n := by
  obtain ⟨n,hn,eq⟩ := (p.occurs (nh m) t).mpr ⟨m,v,rfl⟩
  exact ⟨n,hn,eq,fun q s hq e => p.left hq hn (e.trans eq.symm)⟩

private def fromLeft (a : Tag) (rhs : Net Tag) (k : Nat) : Bool :=
  !unary a && ordinal rhs k == 0

private def child (a : Tag) (rhs : Net Tag) (left : Bool) : Nat :=
  (((kept rhs)[if left || unary a then 0 else 1]?).map Prod.fst).getD 0

private def represents (a : Tag) (rhs : Net Tag) (left : Bool) (old : Tag) : Bool :=
  unary old || (kept rhs).any fun row =>
    row.1 == child a rhs left && fromLeft a rhs row.1 == left && syntaxTag row.2 == syntaxTag old

private def checked (a b : Tag) (rhs : Net Tag) : Bool :=
  represents a rhs true a && represents a rhs false b && (kept rhs).all fun row =>
    let left := fromLeft a rhs row.1
    let old := if left then a else b
    row.1 == child a rhs left && !unary old && syntaxTag old == syntaxTag row.2

set_option maxRecDepth 8192 in
private theorem table (shape : shapePreserving a b = true) (rule : nativeRhs bit a b = some rhs) :
    checked a b rhs = true := by
  cases a <;> cases b <;> first | contradiction | skip
  all_goals cases bit <;> cases rule <;> decide +kernel

private theorem represented (cert : checked a b rhs = true) (side : Bool)
    (vis : unary (if side then a else b) = false) :
    ∃ s, (child a rhs side,s) ∈ rhs.nodes ∧ unary s = false ∧
      fromLeft a rhs (child a rhs side) = side ∧ syntaxTag s = syntaxTag (if side then a else b) := by
  simp only [checked,Bool.and_eq_true] at cert
  have valid : represents a rhs side (if side then a else b) = true := by
    cases side <;> first | exact cert.1.2 | exact cert.1.1
  simp only [represents,vis,Bool.false_or,List.any_eq_true] at valid
  obtain ⟨⟨m,s⟩,mem,h⟩ := valid
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨rfl,origin⟩,tag⟩ := h
  have keptMem := List.mem_filter.mp mem
  exact ⟨s,keptMem.1,Bool.not_eq_true' _ |>.mp keptMem.2,origin,tag⟩

private def prev (base i j : Nat) (a : Tag) (rhs : Net Tag) (n : Nat) :=
  if n < base then n else parent i j a (ordinal rhs (n-base))

private def next (base i j : Nat) (a : Tag) (rhs : Net Tag) (n : Nat) :=
  if n = i then base + child a rhs true else if n = j then base + child a rhs false else n

private theorem named_prev (name : Nat → Nat) (n : Nat) :
    residual base i j a rhs name n = name (prev base i j a rhs n) := by
  unfold residual prev
  split <;> rfl

private theorem predecessor (hit : ActiveAt nativeSignature g i j a b) (cert : checked a b rhs = true)
    (v : Visible (contract nativeSignature g i j a b rhs) n tag) :
    Visible g (prev g.nextId i j a rhs n) tag ∧
      next g.nextId i j a rhs (prev g.nextId i j a rhs n) = n := by
  obtain ⟨s,mem,vis,rfl⟩ := v
  rcases List.mem_append.mp mem with old | born
  · obtain ⟨old,notActive⟩ := List.mem_filter.mp old
    change (n != i && n != j) = true at notActive
    simp only [Bool.and_eq_true,bne_iff_ne] at notActive
    simp only [prev,if_pos (g.lt_nextId_of_mem old),next,if_neg notActive.1,if_neg notActive.2,and_true]
    exact ⟨_,old,vis,rfl⟩
  · obtain ⟨⟨k,t⟩,mem,eq⟩ := List.mem_map.mp born
    cases eq
    have keptMem : (k,s) ∈ kept rhs := List.mem_filter.mpr ⟨mem,by simp [vis]⟩
    obtain ⟨_,valid⟩ := Bool.and_eq_true_iff.mp cert
    have check := List.all_eq_true.mp valid (k,s) keptMem
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at check
    have high : ¬ g.nextId+k < g.nextId := by omega
    simp only [prev,if_neg high,Nat.add_sub_cancel_left,parent]
    change Visible g (if fromLeft a rhs k then i else j) (syntaxTag s) ∧
      next g.nextId i j a rhs (if fromLeft a rhs k then i else j) = _
    cases side : fromLeft a rhs k <;> simp [side] at check ⊢
    · exact ⟨⟨b,hit.2.2.1,check.1.2,check.2⟩,by simp [next,hit.1.symm,check.1.1.symm]⟩
    · exact ⟨⟨a,hit.2.1,check.1.2,check.2⟩,by simp [next,check.1.1.symm]⟩

private theorem successor (wf : g.WellFormed nativeSignature boundary)
    (hit : ActiveAt nativeSignature g i j a b) (cert : checked a b rhs = true)
    (v : Visible g n tag) :
    ∃ m, Visible (contract nativeSignature g i j a b rhs) m tag ∧ prev g.nextId i j a rhs m = n := by
  obtain ⟨t,mem,vis,rfl⟩ := v
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have born (side : Bool) (tag : (if side then a else b) = t) : ∃ m,
      Visible (contract nativeSignature g i j a b rhs) m (syntaxTag t) ∧
      prev g.nextId i j a rhs m = (if side then i else j) := by
    obtain ⟨s,hs,live,whereFrom,st⟩ := represented cert side (tag ▸ vis)
    let q := child a rhs side
    have high : ¬ g.nextId+q < g.nextId := by omega
    refine ⟨g.nextId+q,⟨s,List.mem_append_right _ (List.mem_map.mpr ⟨(q,s),hs,rfl⟩),live,st.trans (congrArg syntaxTag tag)⟩,?_⟩
    simp only [prev,if_neg high,Nat.add_sub_cancel_left,parent]
    change (if fromLeft a rhs q then i else j) = _
    rw [whereFrom]
  by_cases ni : n = i
  · subst n; exact born true (reg.tag_eq hit.2.1 mem)
  by_cases nj : n = j
  · subst n; exact born false (reg.tag_eq hit.2.2.1 mem)
  exact ⟨n,⟨t,contract_retains_node mem ni nj,vis,rfl⟩,by simp [prev,g.lt_nextId_of_mem mem]⟩

theorem step (wf : g.WellFormed nativeSignature boundary) (hit : ActiveAt nativeSignature g i j a b)
    (shape : shapePreserving a b = true) (rule : nativeRhs bit a b = some rhs)
    (name : Nat → Nat) (unique : Named g name) :
    Same g name (contract nativeSignature g i j a b rhs) (residual g.nextId i j a rhs name) := by
  have cert := table shape rule
  refine ⟨unique,?_,?_⟩
  · intro n m s t hn hm eq
    rw [named_prev,named_prev] at eq
    obtain ⟨pn,invn⟩ := predecessor hit cert hn
    obtain ⟨pm,invm⟩ := predecessor hit cert hm
    exact invn.symm.trans ((congrArg _ (unique pn pm eq)).trans invm)
  · intro key t
    constructor
    · rintro ⟨n,hn,eq⟩
      obtain ⟨m,hm,prevEq⟩ := successor wf hit cert hn
      exact ⟨m,hm,by rwa [named_prev,prevEq]⟩
    · rintro ⟨m,hm,eq⟩
      exact ⟨_,(predecessor hit cert hm).1,by rwa [named_prev] at eq⟩

/-- Stable names on a fresh history are the physical source IDs. -/
theorem named_initial (g : Net Tag) : Named g (names []) := fun _ _ eq => eq

theorem ref_fire (wf : r.net.WellFormed nativeSignature boundary) (edge : RefFire o r f u)
    (shape : shapePreserving f.action.positive f.action.negative = true)
    (unique : Named r.net (names r.past)) :
    Same r.net (names r.past) u.net (names u.past) := by
  cases edge with
  | fire hit rule =>
    simp only [DemandSkeletonCuts.names_frame rule]
    exact step wf hit shape rule _ unique

/-- Compose the inventory bijections of exactly the events in the trace.
    Names at the endpoint are computed from its actual physical history. -/
theorem trace (path : Schedule.Trace (RefFire o) fs r u) (wf : r.net.WellFormed nativeSignature boundary)
    (shape : ∀ f ∈ fs, shapePreserving f.action.positive f.action.negative = true)
    (unique : Named r.net (names r.past)) :
    Same r.net (names r.past) u.net (names u.past) := by
  induction path with
  | nil => exact ⟨unique,unique,fun _ _ => Iff.rfl⟩
  | cons edge tail ih =>
    have first := ref_fire wf edge (shape _ (by simp)) unique
    apply first.trans
    apply ih _ (fun f mem => shape f (List.mem_cons_of_mem _ mem)) first.right
    cases edge with
    | fire hit rule => exact contract_wellFormed wf hit (nativeRhs_valid _ _ _ _ rule)

end S8S10.DemandSkeletonInventory
