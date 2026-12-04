import S8S10.FanNativeLayout
import S8S10.Persistence
import S8S10.Isomorphism

namespace S8S10.FanExchangeGraph

/-- Exchange the two consecutive four-cell allocations. Later and earlier IDs stay fixed. -/
def swap (base i : Nat) : Nat :=
  if base ≤ i ∧ i < base+4 then i+4
  else if base+4 ≤ i ∧ i < base+8 then i-4 else i

theorem swap_old (h : i < base) : swap base i = i := by
  unfold swap; (repeat' split) <;> omega

theorem swap_later (h : base+8 ≤ i) : swap base i = i := by
  unfold swap; (repeat' split) <;> omega

theorem swap_first (h : j < 4) : swap base (base+j) = (base+4)+j := by
  unfold swap; (repeat' split) <;> omega

theorem swap_second (h : j < 4) : swap base ((base+4)+j) = base+j := by
  unfold swap; (repeat' split) <;> omega

@[simp] theorem swap_swap (base i : Nat) : swap base (swap base i) = i := by
  unfold swap; (repeat' split) <;> omega

theorem swap_injective {base i j : Nat} (h : swap base i = swap base j) : i = j := by
  simpa using congrArg (swap base) h

abbrev ep (base : Nat) := renameEndpoint (swap base)

@[simp] theorem ep_ep (base : Nat) (e : Endpoint) : ep base (ep base e) = e := by
  cases e <;> simp [ep,renameEndpoint]

structure Correspond (base : Nat) (g h : Net Tag) : Prop where
  next : g.nextId = h.nextId
  later : base+8 ≤ g.nextId
  node : ∀ i t, (i,t) ∈ g.nodes ↔ (swap base i,t) ∈ h.nodes
  wire : ∀ u v, g.HasWire u v ↔ h.HasWire (ep base u) (ep base v)

theorem Correspond.active (rel : Correspond base g h)
    (live : ActiveAt nativeSignature g i j a b) :
    ActiveAt nativeSignature h (swap base i) (swap base j) a b :=
  ⟨fun eq => live.1 (swap_injective eq), (rel.node ..).mp live.2.1,
   (rel.node ..).mp live.2.2.1, live.2.2.2.1,live.2.2.2.2.1,
   (rel.wire ..).mp live.2.2.2.2.2⟩

theorem Correspond.fresh (rel : Correspond base g h) (k : Nat) :
    swap base (g.nextId+k) = h.nextId+k := by
  rw [swap_later (by have := rel.later; omega),rel.next]

theorem contract_member {g rhs : Net Tag} :
    (i,t) ∈ (contract nativeSignature g p n a b rhs).nodes ↔
    ((i,t) ∈ g.nodes ∧ i ≠ p ∧ i ≠ n) ∨
      ∃ j, (j,t) ∈ rhs.nodes ∧ i = g.nextId+j := by
  change (i,t) ∈ (g.nodes.filter (fun e => e.1 != p && e.1 != n)) ++
    rhs.nodes.map (fun e => (g.nextId+e.1,e.2)) ↔ _
  simp only [List.mem_append,List.mem_filter,Bool.and_eq_true,bne_iff_ne,List.mem_map,
    Prod.exists,Prod.mk.injEq]
  grind

private theorem bound_next (g : Net Tag) (up : ∀ i t, (i,t) ∈ g.nodes → i < top) :
    g.nextId ≤ top := by
  rcases g with ⟨nodes, ws⟩
  induction nodes with
  | nil => exact Nat.zero_le _
  | cons hd ns ih =>
    change max (hd.1+1) (Net.nextId (⟨ns,ws⟩ : Net Tag)) ≤ top
    exact Nat.max_le.mpr ⟨up hd.1 hd.2 (by simp), (ih (fun i t m => up i t (List.mem_cons_of_mem _ m)))⟩

structure Four (rhs : Net Tag) : Prop where
  bounded : ∀ k t, (k,t) ∈ rhs.nodes → k < 4
  last : ∃ t, (3,t) ∈ rhs.nodes

theorem next_after {g rhs : Net Tag} (four : Four rhs) :
    (contract nativeSignature g p n a b rhs).nextId = g.nextId+4 := by
  apply Nat.le_antisymm
  · apply bound_next
    intro i t h
    rcases contract_member.mp h with ⟨m,-,-⟩ | ⟨k,m,rfl⟩
    · have := g.lt_nextId_of_mem m; omega
    · have := four.bounded _ _ m; omega
  · obtain ⟨t,m⟩ := four.last
    have live : (g.nextId+3,t) ∈ (contract nativeSignature g p n a b rhs).nodes :=
      contract_member.mpr (.inr ⟨3,m,rfl⟩)
    have := Net.lt_nextId_of_mem live
    omega

abbrev fire (g : Net Tag) (p n : Nat) (a : Tag) (rhs : Net Tag) :=
  contract nativeSignature g p n a .dupNeg rhs

private theorem square_nodes_fwd {g : Net Tag} {rx ry : Net Tag}
    (fx : Four rx) (fy : Four ry)
    (xlow : xp < g.nextId ∧ xn < g.nextId)
    (i : Nat) (t : Tag) (m : (i,t) ∈ (fire (fire g xp xn a rx) yp yn b ry).nodes) :
    (swap g.nextId i,t) ∈ (fire (fire g yp yn b ry) xp xn a rx).nodes := by
  have nx := next_after (g := g) (p := xp) (n := xn) (a := a) (b := .dupNeg) fx
  have ny := next_after (g := g) (p := yp) (n := yn) (a := b) (b := .dupNeg) fy
  rcases contract_member.mp m with ⟨hm,iy,iy'⟩ | ⟨k,km,eq⟩
  · rcases contract_member.mp hm with ⟨old,ix,ix'⟩ | ⟨k,km,rfl⟩
    · rw [swap_old (g.lt_nextId_of_mem old)]
      exact contract_member.mpr (.inl ⟨contract_member.mpr (.inl ⟨old,iy,iy'⟩),ix,ix'⟩)
    · rw [swap_first (fx.bounded _ _ km)]
      exact contract_member.mpr (.inr ⟨k,km,by rw [ny]⟩)
  · rw [nx] at eq
    subst i
    rw [swap_second (fy.bounded _ _ km)]
    exact contract_member.mpr (.inl ⟨contract_member.mpr (.inr ⟨k,km,rfl⟩),by omega,by omega⟩)

theorem square_nodes {g : Net Tag} {rx ry : Net Tag} (fx : Four rx) (fy : Four ry)
    (xlow : xp < g.nextId ∧ xn < g.nextId) (ylow : yp < g.nextId ∧ yn < g.nextId)
    (i : Nat) (t : Tag) :
    (i,t) ∈ (fire (fire g xp xn a rx) yp yn b ry).nodes ↔
      (swap g.nextId i,t) ∈ (fire (fire g yp yn b ry) xp xn a rx).nodes := by
  exact ⟨square_nodes_fwd fx fy xlow i t, fun h => by
    simpa using square_nodes_fwd fy fx ylow _ _ h⟩

theorem advance_nodes {rx : Net Tag} (rel : Correspond base g h) (i : Nat) (t : Tag) :
    (i,t) ∈ (fire g p n a rx).nodes ↔
      (swap base i,t) ∈ (fire h (swap base p) (swap base n) a rx).nodes := by
  rw [contract_member,contract_member]
  constructor
  · rintro (⟨m,ip,jn⟩ | ⟨k,m,rfl⟩)
    · exact .inl ⟨(rel.node ..).mp m, fun eq => ip (swap_injective eq), fun eq => jn (swap_injective eq)⟩
    · exact .inr ⟨k,m,rel.fresh k⟩
  · rintro (⟨m,ip,jn⟩ | ⟨k,m,eq⟩)
    · exact .inl ⟨(rel.node ..).mpr m,fun e => ip (congrArg _ e),fun e => jn (congrArg _ e)⟩
    · exact .inr ⟨k,m,swap_injective (eq.trans (rel.fresh k).symm)⟩


private theorem hasWire_symm {g : Net Tag} {u v : Endpoint} (h : g.HasWire u v) : g.HasWire v u := h.symm

private def Below (base : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port i _ => i < base

private theorem ep_old (h : Below base e) : ep base e = e := by
  cases e with
  | pin => rfl
  | port => exact congrArg (fun n => Endpoint.port n _) (swap_old h)

private theorem fresh_away (lo : p < base ∧ n < base) (k s : Nat) :
    (Endpoint.port (base+k) s).away p n := by
  change base+k ≠ p ∧ base+k ≠ n; omega

private theorem disjoint_away (apart : DisjointPair xp xn yp yn) (e : Endpoint)
    (touched : ¬ e.away xp xn) : e.away yp yn := by
  cases e with
  | pin => trivial
  | port => simp only [Endpoint.away] at *; unfold DisjointPair at apart; grind

/-- Uniform boundary routing of a touched endpoint for every fresh base. -/
private def BornRoute (R : Nat → Endpoint → Option Endpoint) (e : Endpoint) : Prop :=
  (∀ b, R b e = none) ∨ ∃ k s, k < 4 ∧ ∀ b, R b e = some (.port (b+k) s)

private structure RouteLaw (g : Net Tag) (p n : Nat) (R : Nat → Endpoint → Option Endpoint) : Prop where
  away : ∀ b e, e.away p n → R b e = some e
  born : ∀ e d, g.HasWire e d → ¬ e.away p n → BornRoute R e

private theorem reverseApart (h : DisjointPair p n q m) : DisjointPair q m p n :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

private theorem commute_endpoint (apart : DisjointPair xp xn yp yn)
    (xlow : xp < base ∧ xn < base) (ylow : yp < base ∧ yn < base)
    (xl : RouteLaw g xp xn X) (yl : RouteLaw g yp yn Y)
    (edge : g.HasWire e d) (bounded : Below base e) (h₁ : X base e = some t)
    (h₂ : Y (base+4) t = some u) :
    ∃ s, Y base e = some s ∧ X (base+4) s = some (ep base u) := by
  by_cases ex : e.away xp xn
  · have := (xl.away base e ex).symm.trans h₁
    cases Option.some.inj this
    by_cases ey : e.away yp yn
    · have := (yl.away (base+4) e ey).symm.trans h₂
      cases Option.some.inj this
      exact ⟨e,yl.away _ _ ey,by rw [ep_old bounded]; exact xl.away _ _ ex⟩
    · rcases yl.born _ _ edge ey with dead | ⟨k,s,small,born⟩
      · rw [dead] at h₂; contradiction
      · have eq := Option.some.inj ((born _).symm.trans h₂)
        subst u
        refine ⟨_,born _,?_⟩
        simpa [ep,renameEndpoint,swap_second small] using xl.away (base+4) _ (fresh_away xlow k s)
  · rcases xl.born _ _ edge ex with dead | ⟨k,s,small,born⟩
    · rw [dead] at h₁; contradiction
    · have eq := Option.some.inj ((born _).symm.trans h₁)
      subst t
      have eq := Option.some.inj ((yl.away _ _ (fresh_away ylow k s)).symm.trans h₂)
      subst u
      refine ⟨e,yl.away _ _ (disjoint_away apart e ex),?_⟩
      simpa [ep,renameEndpoint,swap_first small] using born (base+4)

def Model (g h : Net Tag) (R : Nat → Endpoint → Option Endpoint)
    (G : Nat → Endpoint → Endpoint → Prop) (base : Nat) : Prop :=
  ∀ u v, h.HasWire u v ↔
    (∃ e d, g.HasWire e d ∧ R base e = some u ∧ R base d = some v) ∨ G base u v

private structure GridLaw (G : Nat → Endpoint → Endpoint → Prop) : Prop where
  above : ∀ {b u v p n}, p < b → n < b → G b u v → u.away p n ∧ v.away p n
  first : ∀ {b u v}, G b u v → G (b+4) (ep b u) (ep b v)
  second : ∀ {b u v}, G (b+4) u v → G b (ep b u) (ep b v)

private theorem square_wires_fwd (bounded : ∀ e d, g.HasWire e d → Below base e)
    (apart : DisjointPair xp xn yp yn)
    (xlow : xp < base ∧ xn < base) (ylow : yp < base ∧ yn < base)
    (xl : RouteLaw g xp xn X) (yl : RouteLaw g yp yn Y) (gr : GridLaw G)
    (x : Model g gx X G base) (xy : Model gx gxy Y G (base+4))
    (y : Model g gy Y G base) (yx : Model gy gyx X G (base+4))
    (h : gxy.HasWire u v) : gyx.HasWire (ep base u) (ep base v) := by
  apply (yx ..).mpr
  rcases (xy ..).mp h with ⟨a,b,ab,ha,hb⟩ | fresh
  · rcases (x ..).mp ab with ⟨e,d,ed,ea,db⟩ | fresh
    · obtain ⟨j,ej,ju⟩ := commute_endpoint apart xlow ylow xl yl ed (bounded _ _ ed) ea ha
      obtain ⟨k,dk,kv⟩ := commute_endpoint apart xlow ylow xl yl (hasWire_symm ed)
        (bounded _ _ (hasWire_symm ed)) db hb
      exact .inl ⟨j,k,(y ..).mpr (.inl ⟨e,d,ed,ej,dk⟩),ju,kv⟩
    · obtain ⟨aa,bb⟩ := gr.above ylow.1 ylow.2 fresh
      have au := Option.some.inj ((yl.away _ _ aa).symm.trans ha)
      have bv := Option.some.inj ((yl.away _ _ bb).symm.trans hb)
      subst u; subst v
      exact .inr (gr.first fresh)
  · have born := gr.second fresh
    obtain ⟨au,bv⟩ := gr.above xlow.1 xlow.2 born
    exact .inl ⟨_,_,(y ..).mpr (.inr born),xl.away _ _ au,xl.away _ _ bv⟩

private theorem advance_wires_fwd (rel : Correspond base g h)
    (m : Model g g' X G g.nextId) (m' : Model h h' Y G h.nextId)
    (move : ∀ e u, X g.nextId e = some u → Y h.nextId (ep base e) = some (ep base u))
    (grid : ∀ u v, G g.nextId u v → G h.nextId (ep base u) (ep base v))
    (old : g'.HasWire u v) : h'.HasWire (ep base u) (ep base v) := by
  apply (m' ..).mpr
  rcases (m ..).mp old with ⟨e,d,ed,eu,dv⟩ | born
  · exact .inl ⟨_,_,(rel.wire ..).mp ed,move _ _ eu,move _ _ dv⟩
  · exact .inr (grid _ _ born)

theorem Correspond.symm (rel : Correspond base g h) : Correspond base h g :=
  ⟨rel.next.symm,rel.next ▸ rel.later,fun i t => by simpa using (rel.node (swap base i) t).symm,
   fun u v => by simpa using (rel.wire (ep base u) (ep base v)).symm⟩


open FanNativeWires

theorem four_of_native (k : a = .dupPos ∨ a = .lam)
    (sel : nativeRhs false a .dupNeg = some rhs) : Four rhs := by
  rcases k with rfl | rfl
  all_goals
    cases sel
    constructor
    · intro i t mem
      first
      | change (i,t) ∈ [(0,.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] at mem
      | change (i,t) ∈ [(0,.lam),(1,.lam),(2,.dupPos),(3,.dupNeg)] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      omega
    · first | exact ⟨.dupNeg,by decide⟩ | exact ⟨.dupPos,by decide⟩

private theorem native_route (g : Net Tag) (p n : Nat) (a : Tag) :
    RouteLaw g p n (route a p n) := by
  constructor
  · intro base e away
    cases e with
    | pin => rfl
    | port i s => exact (by simp [route,away.1,away.2])
  · intro e d _ touched
    cases e with
    | pin => exact False.elim (touched trivial)
    | port i s =>
      change ¬ (i ≠ p ∧ i ≠ n) at touched
      by_cases pos : i = p
      · by_cases bad : s = 0 ∨ 2 < s
        · exact .inl (by simp [route,pos,bad])
        · exact .inr ⟨if a = .dupPos then s-1 else 2+(s-1),0,by split <;> omega,by simp [route,pos,bad]⟩
      · have neg : i = n := by grind
        by_cases bad : s = 0 ∨ 2 < s
        · exact .inl (by simp [route,neg,bad])
        · exact .inr ⟨if a = .dupPos then 2+(s-1) else s-1,0,by split <;> omega,by simp [route,neg,bad,show n ≠ p by grind]⟩

private theorem grid_map (grid : Grid b u v) (f : Nat → Nat)
    (maps : ∀ i, i < 4 → f (b+i) = b'+i) :
    Grid b' (renameEndpoint f u) (renameEndpoint f v) := by
  obtain ⟨i,j,hi,hj,orient⟩ := grid
  refine ⟨i,j,hi,hj,?_⟩
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [renameEndpoint,maps i (by omega),maps (2+j) (by omega)]

private theorem native_grid : GridLaw Grid := by
  constructor
  · intro b u v p n hp hn grid
    obtain ⟨i,j,_,_,orient⟩ := grid
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨fresh_away ⟨hp,hn⟩ _ _,fresh_away ⟨hp,hn⟩ _ _⟩
  · exact fun h => grid_map h _ fun _ => swap_first
  · exact fun h => grid_map h _ fun _ => swap_second

private theorem route_move (rel : Correspond base g h)
    (old : route a p n g.nextId e = some u) :
    route a (swap base p) (swap base n) h.nextId (ep base e) = some (ep base u) := by
  cases e with
  | pin k => cases old; rfl
  | port i s =>
    have inj (i j : Nat) : swap base i = swap base j ↔ i = j :=
      ⟨swap_injective,congrArg _⟩
    dsimp only [ep,renameEndpoint]
    simp only [route,inj] at old ⊢
    (repeat' split at old) <;> simp_all
    all_goals cases old <;> first | rfl | exact congrArg (fun i => Endpoint.port i 0) (rel.fresh _).symm

/-- With the concrete one-step native wire description, no independent layout
    at the join of the square needs to be supplied. -/
theorem join_models (reg : Regular g)
    (hx : ActiveAt nativeSignature g xp xn a .dupNeg)
    (hy : ActiveAt nativeSignature g yp yn b .dupNeg)
    (apart : DisjointPair xp xn yp yn) (fx : Four rx) (fy : Four ry)
    (x : Model g (fire g xp xn a rx) (route a xp xn) Grid g.nextId)
    (y : Model g (fire g yp yn b ry) (route b yp yn) Grid g.nextId)
    (xy : Model (fire g xp xn a rx) (fire (fire g xp xn a rx) yp yn b ry) (route b yp yn) Grid
      (fire g xp xn a rx).nextId)
    (yx : Model (fire g yp yn b ry) (fire (fire g yp yn b ry) xp xn a rx) (route a xp xn) Grid
      (fire g yp yn b ry).nextId) :
    Correspond g.nextId (fire (fire g xp xn a rx) yp yn b ry) (fire (fire g yp yn b ry) xp xn a rx) := by
  have xlow := And.intro (g.lt_nextId_of_mem hx.2.1) (g.lt_nextId_of_mem hx.2.2.1)
  have ylow := And.intro (g.lt_nextId_of_mem hy.2.1) (g.lt_nextId_of_mem hy.2.2.1)
  have bounded (e d : Endpoint) (ed : g.HasWire e d) : Below g.nextId e := by
    cases e with
    | pin => trivial
    | port => exact below_of_wire reg ed
  have nx : (fire g xp xn a rx).nextId = g.nextId+4 := next_after fx
  have ny : (fire g yp yn b ry).nextId = g.nextId+4 := next_after fy
  rw [nx] at xy
  rw [ny] at yx
  refine ⟨?_,?_,square_nodes fx fy xlow ylow,?_⟩
  · rw [next_after fx,next_after fy,nx,ny]
  · rw [next_after fy,nx]; omega
  · intro u v
    exact ⟨square_wires_fwd bounded apart xlow ylow (native_route ..) (native_route ..) native_grid
        x xy y yx,fun w => by
      simpa using square_wires_fwd bounded (reverseApart apart) ylow xlow (native_route ..)
        (native_route ..) native_grid y yx x xy w⟩

theorem advance_models (rel : Correspond base g h) (four : Four rhs)
    (left : Model g (fire g p n a rhs) (route a p n) Grid g.nextId)
    (right : Model h (fire h (swap base p) (swap base n) a rhs)
      (route a (swap base p) (swap base n)) Grid h.nextId) :
    Correspond base (fire g p n a rhs) (fire h (swap base p) (swap base n) a rhs) := by
  have grid {g h} (rel : Correspond base g h) {u v} (m : Grid g.nextId u v) :
      Grid h.nextId (ep base u) (ep base v) := grid_map m _ (fun k _ => rel.fresh k)
  refine ⟨by rw [next_after four,next_after four,rel.next],?_,advance_nodes rel,?_⟩
  · rw [next_after four]; have := rel.later; omega
  · intro u v
    refine ⟨advance_wires_fwd rel left right (fun _ _ => route_move rel) (fun _ _ => grid rel),?_⟩
    intro w
    have move (e o : Endpoint)
        (m : route a (swap base p) (swap base n) h.nextId e = some o) :
        route a p n g.nextId (ep base e) = some (ep base o) := by simpa using route_move rel.symm m
    simpa using advance_wires_fwd rel.symm right left move (fun _ _ => grid rel.symm) w

end S8S10.FanExchangeGraph
