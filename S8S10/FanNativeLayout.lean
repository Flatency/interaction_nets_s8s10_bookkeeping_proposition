import S8S10.Native

namespace S8S10.FanNativeWires

/-- Substitution on the four consumed auxiliary endpoints. -/
def route (positive : Tag) (p n base : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i = p then
      if s = 0 ∨ 2 < s then none
      else some (.port (base + (if positive = .dupPos then s-1 else 2+(s-1))) 0)
    else if i = n then
      if s = 0 ∨ 2 < s then none
      else some (.port (base + (if positive = .dupPos then 2+(s-1) else s-1)) 0)
    else some (.port i s)

/-- The two copies and two fronts share the same four internal wires in both rules. -/
def Grid (base : Nat) (u v : Endpoint) : Prop :=
  ∃ i j : Nat, i < 2 ∧ j < 2 ∧
    ((u = .port (base+i) (j+1) ∧ v = .port (base+(2+j)) (i+1)) ∨
     (v = .port (base+i) (j+1) ∧ u = .port (base+(2+j)) (i+1)))

def ends (ws : List Wire) := ws.flatMap fun w => [w.1,w.2]

structure Regular (g : Net Tag) : Prop where
  nodes : (g.nodes.map Prod.fst).Nodup
  unique : (ends g.wires).Nodup
  declared : ∀ {i k}, Endpoint.port i k ∈ ends g.wires →
    ∃ t, (i,t) ∈ g.nodes ∧ k ≤ t.aux.length

theorem end_of_wire {g : Net α} (h : g.HasWire u v) : u ∈ ends g.wires := by
  rcases h with h|h
  · exact List.mem_flatMap.mpr ⟨_,h,by simp⟩
  · exact List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem below_of_wire (reg : Regular g) (h : g.HasWire (.port i k) d) : i < g.nextId := by
  obtain ⟨_,node,_⟩ := reg.declared (end_of_wire h)
  exact g.lt_nextId_of_mem node

theorem Regular.tag_eq (reg : Regular g) (node : (i,t) ∈ g.nodes) (mem : (i,t') ∈ g.nodes) : t = t' := by
  have eqTag {xs : List (Nat × Tag)} (nd : (xs.map Prod.fst).Nodup)
      (h : (i,t) ∈ xs) (h' : (i,t') ∈ xs) : t = t' := by
    induction xs with
    | nil => simp at h
    | cons z xs ih =>
      obtain ⟨j,u⟩ := z
      obtain ⟨hn,tail⟩ := List.nodup_cons.mp nd
      have skip (a : Tag) (mem : (j,a) ∈ xs) : False :=
        hn (List.mem_map_of_mem (f := Prod.fst) (a := (j,a)) mem)
      simp only [List.mem_cons,Prod.mk.injEq] at h h'
      grind
  exact eqTag reg.nodes node mem

theorem slot_of_wire (reg : Regular g) (node : (i,t) ∈ g.nodes)
    (h : g.HasWire (.port i k) d) : k ≤ t.aux.length := by
  obtain ⟨t',mem,bound⟩ := reg.declared (end_of_wire h)
  rwa [reg.tag_eq node mem]

private theorem lookup_member {l : List (Endpoint × Polarity)} (h : l.lookup e = some t) :
    (e,t) ∈ l := by
  induction l with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨k,v⟩ := head
    by_cases eq : e = k
    · subst k; simp at h; simp [h]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem Regular.of_wellFormed {boundary : List Polarity} (wf : g.WellFormed nativeSignature boundary) :
    Regular g := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq] at wf
  refine ⟨wf.1.1.1,wf.1.1.2,?_⟩
  intro i k hi
  obtain ⟨⟨u,v⟩,wire,edge⟩ := List.mem_flatMap.mp hi
  have polar := List.all_eq_true.mp wf.2 (u,v) wire
  let ports := g.portList nativeSignature boundary
  change (match ports.lookup u, ports.lookup v with
    | some p, some q => p.flip == q
    | _,_ => false) = true at polar
  have listed : ∃ t, (Endpoint.port i k,t) ∈ ports := by
    cases hu : ports.lookup u with
    | none => simp [hu] at polar
    | some pu =>
      cases hv : ports.lookup v with
      | none => simp [hu,hv] at polar
      | some pv =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
        rcases edge with rfl | rfl
        · exact ⟨_,lookup_member hu⟩
        · exact ⟨_,lookup_member hv⟩
  obtain ⟨sign,mem⟩ := listed
  rcases List.mem_append.mp mem with pin | obj
  · obtain ⟨⟨q,j⟩,_,eq⟩ := List.mem_map.mp pin
    cases eq
  · obtain ⟨⟨n,t⟩,nt,localMem⟩ := List.mem_flatMap.mp obj
    obtain ⟨⟨p,s⟩,slot,eq⟩ := List.mem_map.mp localMem
    cases eq
    have bound := List.snd_lt_of_mem_zipIdx slot
    exact ⟨t,nt,by simp [nativeSignature] at bound; omega⟩

end S8S10.FanNativeWires
