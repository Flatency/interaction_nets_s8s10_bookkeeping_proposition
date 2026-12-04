import S8S10.Translation

namespace S8S10.Compiler.IdentityOperandEmission

/-- Only the sink can be outside the interval allocated by this fragment. -/
def InFragment (sink : Endpoint) (base limit : Nat) (e : Endpoint) : Prop :=
  e = sink ∨ ∃ i s, e = .port i s ∧ base ≤ i ∧ i < limit

private theorem grow (h : InFragment sink lo n e) (le : n ≤ m) : InFragment sink lo m e := by
  rcases h with h | ⟨i,s,h,l,u⟩
  · exact .inl h
  · exact .inr ⟨i,s,h,l,Nat.lt_of_lt_of_le u le⟩

structure Relocation (a b : Builder) (node : Nat → Nat) (ep : Endpoint → Endpoint) : Prop where
  nodeAt : ∀ k, node (a.next + k) = b.next + k
  portAt : ∀ k s, ep (.port (a.next + k) s) = .port (b.next + k) s

def mapNode (node : Nat → Nat) (v : Nat × Tag) := (node v.1,v.2)
def mapWire (ep : Endpoint → Endpoint) (w : Wire) := (ep w.1,ep w.2)
def mapUse (ep : Endpoint → Endpoint) (u : Nat × Endpoint) := (u.1,ep u.2)

/-- Two ordered fragments with possibly unrelated builder headers. -/
def Fragments (a b : Builder) (node : Nat → Nat) (ep : Endpoint → Endpoint) (sink : Endpoint)
    (x y : Builder) : Prop := ∃ k ns ws,
  x.next = a.next + k ∧ y.next = b.next + k ∧ x.nodes = ns ++ a.nodes ∧ y.nodes = ns.map (mapNode node) ++ b.nodes ∧
  x.wires = ws ++ a.wires ∧ y.wires = ws.map (mapWire ep) ++ b.wires ∧
  (∀ z ∈ ns, a.next ≤ z.1 ∧ z.1 < x.next) ∧
  (∀ w ∈ ws, InFragment sink a.next x.next w.1 ∧ InFragment sink a.next x.next w.2)

private theorem start : Fragments a b node ep sink a b := ⟨0,[],[],rfl,rfl,rfl,rfl,rfl,rfl,by simp,by simp⟩

private theorem Fragments.port (h : Fragments a b node ep sink x y) (ren : Relocation a b node ep) (s : Nat) :
    ep (.port x.next s) = .port y.next s := by
  obtain ⟨k,_,_,hx,hy,_⟩ := h
  rw [hx,hy,ren.portAt]

private theorem Fragments.fresh (h : Fragments a b node ep sink x y) (s : Nat) :
    InFragment sink a.next (x.next+1) (.port x.next s) := by
  obtain ⟨k,_,_,hx,_⟩ := h
  exact .inr ⟨_,s,rfl,by omega,by omega⟩

private theorem Fragments.cell (h : Fragments a b node ep sink x y) (ren : Relocation a b node ep) (tag : Tag) :
    Fragments a b node ep sink (x.cell tag) (y.cell tag) := by
  obtain ⟨k,ns,ws,hx,hy,xn,yn,xw,yw,ids,ends⟩ := h
  refine ⟨k+1,(x.next,tag)::ns,ws,congrArg (·+1) hx,congrArg (·+1) hy,by simp [Builder.cell,xn],?_,xw,yw,?_,?_⟩
  · simp [Builder.cell,yn,mapNode,hx,hy,ren.nodeAt]
  · intro z mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨by simp [hx],Nat.lt_succ_self _⟩
    · exact ⟨(ids z old).1,Nat.lt_trans (ids z old).2 (Nat.lt_succ_self _)⟩
  · intro w mem
    exact ⟨grow (ends w mem).1 (Nat.le_succ _),grow (ends w mem).2 (Nat.le_succ _)⟩

private theorem Fragments.link (h : Fragments a b node ep sink x y)
    (u : InFragment sink a.next x.next e) (v : InFragment sink a.next x.next f) :
    Fragments a b node ep sink (x.link e f) (y.link (ep e) (ep f)) := by
  obtain ⟨k,ns,ws,hx,hy,xn,yn,xw,yw,ids,ends⟩ := h
  refine ⟨k,ns,(e,f)::ws,hx,hy,xn,yn,by simp [Builder.link,xw],by simp [Builder.link,yw,mapWire],ids,?_⟩
  intro w mem
  rcases List.mem_cons.mp mem with rfl|old
  · exact ⟨u,v⟩
  · exact ends _ old

private theorem beginCell (rel : Fragments a b node ep sink x y) (ren : Relocation a b node ep)
    (e : InFragment sink a.next x.next p) (tag : Tag) (slot : Nat) :
    Fragments a b node ep sink ((x.cell tag).link p (.port x.next slot))
      ((y.cell tag).link (ep p) (.port y.next slot)) := by
  rw [← rel.port ren slot]
  exact (rel.cell ren tag).link (grow e (Nat.le_succ _)) (rel.fresh _)

theorem bindTreeAux_relocate (ren : Relocation a b node ep) (fuel : Nat) (x y : Builder) (src : Endpoint) (xs : List Endpoint)
    (bound : xs.length ≤ fuel) (rel : Fragments a b node ep sink x y) (source : InFragment sink a.next x.next src)
    (ends : ∀ z ∈ xs, InFragment sink a.next x.next z) :
    let left := bindTreeAux fuel x src xs bound
    let right := bindTreeAux fuel y (ep src) (xs.map ep) (by simpa using bound)
    Fragments a b node ep sink left right ∧ x.next ≤ left.next := by
  induction fuel generalizing x y src xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    exact ⟨beginCell rel ren source _ _,Nat.le_succ _⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨beginCell rel ren source _ _,Nat.le_succ _⟩
    | cons a' xs =>
      cases xs with
      | nil => exact ⟨rel.link source (ends _ List.mem_cons_self),Nat.le_refl _⟩
      | cons b' tail =>
        let l := a' :: b' :: tail
        let mid := l.length / 2
        have hl : (l.take mid).length ≤ fuel := by simp [l,mid] at bound ⊢; omega
        have hr : (l.drop mid).length ≤ fuel := by simp [l,mid] at bound ⊢; omega
        let x' := (x.cell .dupNeg).link src (.port x.next 0)
        let y' := (y.cell .dupNeg).link (ep src) (.port y.next 0)
        have sub := beginCell rel ren source .dupNeg 0
        have one := ih x' y' (.port x.next 1) (l.take mid) hl sub (rel.fresh 1)
          (fun z mem => grow (ends z (List.mem_of_mem_take mem)) (Nat.le_succ _))
        have two := ih _ _ (.port x.next 2) (l.drop mid) hr one.1 (grow (rel.fresh 2) one.2)
          (fun z mem => grow (ends z (List.mem_of_mem_drop mem)) (Nat.le_trans (Nat.le_succ _) one.2))
        simp only [rel.port ren] at two
        simp only [List.map_cons,bindTreeAux,List.length_cons,List.length_map]
        simpa only [l,mid,List.map_take,List.map_drop,List.map_cons,List.length_cons,x',y'] using
          And.intro two.1 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans one.2 two.2))

private theorem sinks_map (ep : Endpoint → Endpoint) (uses : Uses) :
    binderSinks (uses.map (mapUse ep)) = (binderSinks uses).map ep ∧
    outerUses (uses.map (mapUse ep)) = (outerUses uses).map (mapUse ep) := by
  induction uses with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨i,p⟩ := v
    cases i <;> simp [mapUse,binderSinks,outerUses] at ih ⊢ <;> simp_all

private theorem sinks_inside {P : Endpoint → Prop} {uses : Uses} (h : ∀ u ∈ uses, P u.2) :
    (∀ p ∈ binderSinks uses, P p) ∧ ∀ u ∈ outerUses uses, P u.2 := by
  constructor
  · intro p mem
    obtain ⟨⟨i,v⟩,prior,eq⟩ := List.mem_filterMap.mp mem
    cases i <;> cases eq
    exact h _ prior
  · intro u mem
    obtain ⟨⟨i,v⟩,prior,eq⟩ := List.mem_filterMap.mp mem
    have hp := h (i,v) prior
    cases i <;> cases eq
    exact hp

/-- Placement paths may differ. Agreement is required only on the
    corresponding subtree of syntax addresses. -/
def Placements (A B : Placement) (p q : List Branch) := ∀ ds, A (p ++ ds) = B (q ++ ds)

private theorem Placements.under (h : Placements A B p q) (d : Branch) : Placements A B (p++[d]) (q++[d]) := by
  intro ds
  simpa using h (d::ds)

private theorem emitFrom (ren : Relocation a b node ep) (t : Term) (p q : List Branch) (src : Endpoint) (x y : Builder)
    (paths : Placements A B p q) (rel : Fragments a b node ep sink x y) (held : InFragment sink a.next x.next src) :
    let left := emit A p src x t
    let right := emit B q (ep src) y t
    Fragments a b node ep sink left.1 right.1 ∧ x.next ≤ left.1.next ∧ right.2 = left.2.map (mapUse ep) ∧
      ∀ u ∈ left.2, InFragment sink a.next left.1.next u.2 := by
  induction t generalizing p q src x y with
  | var i =>
    exact ⟨rel,Nat.le_refl _,rfl,fun u h => (List.mem_singleton.mp h).symm ▸ held⟩
  | lam t ih =>
    let x' := (x.cell .lam).link src (.port x.next 0)
    let y' := (y.cell .lam).link (ep src) (.port y.next 0)
    have sub := ih (p++[.body]) (q++[.body]) (.port x.next 2) x' y' (paths.under .body) (beginCell rel ren held _ _) (rel.fresh 2)
    change _ ∧ _ ∧ _ ∧ _ at sub
    have scope := sinks_inside sub.2.2.2
    have bound := bindTreeAux_relocate ren _ _ _ (.port x.next 1) _ (Nat.le_refl _) sub.1 (grow (rel.fresh 1) sub.2.1) scope.1
    simp only [rel.port ren] at sub bound
    have eq := sub.2.2.1
    dsimp only [x',y'] at eq
    simp only [emit,bindTree,eq,(sinks_map ..).1,(sinks_map ..).2,List.length_map]
    exact ⟨bound.1,Nat.le_trans (Nat.le_succ _) (Nat.le_trans sub.2.1 bound.2),trivial,
      fun u mem => grow (scope.2 u mem) bound.2⟩
  | app f a' hf ha =>
    have tag : A p = B q := by simpa using paths []
    let d := A p
    let tag' := if d then Tag.app else .lapp
    let k := if d then 2 else 0
    let fn := if d then 0 else 2
    let x' := (x.cell tag').link src (.port x.next k)
    let y' := (y.cell tag').link (ep src) (.port y.next k)
    have one := hf (p++[.fn]) (q++[.fn]) (.port x.next fn) x' y' (paths.under .fn) (beginCell rel ren held _ _) (rel.fresh fn)
    have two := ha (p++[.arg]) (q++[.arg]) (.port x.next 1) _ _ (paths.under .arg) one.1 (grow (rel.fresh 1) one.2.1)
    simp only [rel.port ren] at one two
    simp only [emit,← tag,List.map_append]
    refine ⟨two.1,Nat.le_trans (Nat.le_succ _) (Nat.le_trans one.2.1 two.2.1),?_,?_⟩
    · exact congr (congrArg List.append one.2.2.1) two.2.2.1
    · intro u mem
      rcases List.mem_append.mp mem with left|right
      · exact grow (one.2.2.2 u left) two.2.1
      · exact two.2.2.2 u right

theorem emit_relocate (ren : Relocation a b node ep) (paths : Placements A B p q) (t : Term) (sink : Endpoint) :
    let left := emit A p sink a t
    let right := emit B q (ep sink) b t
    Fragments a b node ep sink left.1 right.1 ∧ right.2 = left.2.map (mapUse ep) ∧
      ∀ u ∈ left.2, InFragment sink a.next left.1.next u.2 := by
  have h := emitFrom ren t p q sink a b paths start (.inl rfl)
  exact ⟨h.1,h.2.2⟩

end S8S10.Compiler.IdentityOperandEmission
