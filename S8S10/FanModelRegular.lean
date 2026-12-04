import S8S10.FanExchangeGraph
import S8S10.FanNativeModel

namespace S8S10.FanNativeWires

private def undo (a : Tag) (p n base : Nat) : Endpoint → Endpoint
  | .pin z => .pin z
  | .port i k =>
    if i < base then .port i k
    else if i < base+2 then .port (if a = .dupPos then p else n) (i-base+1)
    else .port (if a = .dupPos then n else p) (i-(base+2)+1)

private theorem inverse_on_ends (reg : Regular g) (mem : e ∈ ends g.wires)
    (h : route a p n g.nextId e = some out) : undo a p n g.nextId out = e := by
  cases e with
  | pin k => cases h; rfl
  | port i k =>
    obtain ⟨tag,hit,_⟩ := reg.declared mem
    have low := g.lt_nextId_of_mem hit
    by_cases ip : i = p
    · by_cases bad : k = 0 ∨ 2 < k
      · simp [route,ip,bad] at h
      · have small : k = 1 ∨ k = 2 := by omega
        rcases small with rfl | rfl <;> by_cases dup : a = .dupPos <;>
          simp [route,ip,dup] at h <;> subst out <;> simp [undo,dup,ip] <;> omega
    · by_cases ineg : i = n
      · subst i
        by_cases bad : k = 0 ∨ 2 < k
        · simp [route,ip,bad] at h
        · have small : k = 1 ∨ k = 2 := by omega
          rcases small with rfl | rfl <;> by_cases dup : a = .dupPos <;>
            simp [route,ip,dup] at h <;> subst out <;> simp [undo,dup] <;> omega
      · simp [route,ip,ineg] at h
        subst out
        simp [undo,low]

/-- Dropping an edge with a suppressed endpoint drops both endpoints.
    Decoding the remaining routed edges gives a sublist of the original ends. -/
private theorem decoded_sublist {f : Endpoint → Option Endpoint} {decode : Endpoint → Endpoint}
    (ws : List Wire) (inverse : ∀ e ∈ ends ws, ∀ u, f e = some u → decode u = e) :
    ((ends (ws.filterMap (routedEdge f))).map decode).Sublist (ends ws) := by
  induction ws with
  | nil => exact .slnil
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    have sub := ih (fun e m => inverse e (by simp [ends] at m ⊢; grind))
    cases hu : f u with
    | none => simpa [ends,routedEdge,hu] using (sub.cons v).cons u
    | some x =>
      cases hv : f v with
      | none => simpa [ends,routedEdge,hu,hv] using (sub.cons v).cons u
      | some y =>
        have ex := inverse u (by simp [ends]) x hu
        have ey := inverse v (by simp [ends]) y hv
        simpa [ends,routedEdge,hu,hv,ex,ey] using (sub.cons₂ v).cons₂ u

private theorem end_preimage {f : Endpoint → Option Endpoint}
    (h : z ∈ ends (ws.filterMap (routedEdge f))) : ∃ e ∈ ends ws, f e = some z := by
  obtain ⟨⟨u,v⟩,mv,last⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨x,y⟩,orig,selected⟩ := List.mem_filterMap.mp mv
  cases hx : f x with
  | none => simp [routedEdge,hx] at selected
  | some x' =>
    cases hy : f y with
    | none => simp [routedEdge,hx,hy] at selected
    | some y' =>
      obtain ⟨rfl,rfl⟩ := (by simpa [routedEdge,hx,hy] using selected : x' = u ∧ y' = v)
      rcases List.mem_cons.mp last with rfl | tail
      · exact ⟨x,List.mem_flatMap.mpr ⟨_,orig,by simp⟩,hx⟩
      · obtain rfl := List.mem_singleton.mp tail
        exact ⟨y,List.mem_flatMap.mpr ⟨_,orig,by simp⟩,hy⟩

private theorem routed_port {base p n i k : Nat} {e : Endpoint}
    (h : route a p n base e = some (.port i k)) :
    (e = .port i k ∧ i ≠ p ∧ i ≠ n) ∨ (∃ j, j < 4 ∧ i = base+j ∧ k = 0) := by
  cases e with
  | pin => simp [route] at h
  | port j s =>
    by_cases hp : j = p
    · by_cases bad : s = 0 ∨ 2 < s
      · simp [route,hp,bad] at h
      · simp [route,hp,bad] at h
        exact .inr ⟨_,by split <;> omega,h.1.symm,h.2.symm⟩
    · by_cases hn : j = n
      · subst j
        by_cases bad : s = 0 ∨ 2 < s
        · simp [route,hp,bad] at h
        · simp [route,hp,bad] at h
          exact .inr ⟨_,by split <;> omega,h.1.symm,h.2.symm⟩
      · simp [route,hp,hn] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .inl ⟨rfl,hp,hn⟩

private theorem grid_end (m : e ∈ ends (gridWires base)) :
    ∃ j k, j < 4 ∧ 0 < k ∧ k ≤ 2 ∧ e = .port (base+j) k := by
  simp only [gridWires,ends,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,_,by decide,by decide,by decide,rfl⟩

private theorem grid_unique (base : Nat) : (ends (gridWires base)).Nodup := by
  simp [ends,gridWires,List.nodup_cons,Endpoint.port.injEq]

private theorem new_node (kind : a = .dupPos ∨ a = .lam)
    (selected : nativeRhs false a .dupNeg = some rhs) {k : Nat} (small : k < 4) :
    ∃ t, (k,t) ∈ rhs.nodes ∧ 2 ≤ t.aux.length := by
  rcases kind with rfl | rfl <;> cases selected <;>
    (have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
     rcases h with rfl|rfl|rfl|rfl <;>
       first | exact ⟨.dupNeg,by decide,by decide⟩ | exact ⟨.dupPos,by decide,by decide⟩ |
               exact ⟨.lam,by decide,by decide⟩)

private theorem nodes_after (reg : Regular g) (kind : a = .dupPos ∨ a = .lam)
    (selected : nativeRhs false a .dupNeg = some rhs) :
    ((contract nativeSignature g p n a .dupNeg rhs).nodes.map Prod.fst).Nodup := by
  let old := (g.nodes.filter (fun node => node.1 != p && node.1 != n)).map Prod.fst
  have uniq : old.Nodup := reg.nodes.sublist (List.filter_sublist.map _)
  have lo : ∀ i ∈ old, i < g.nextId := by
    intro i m
    obtain ⟨⟨j,t⟩,mem,rfl⟩ := List.mem_map.mp m
    exact g.lt_nextId_of_mem (List.mem_filter.mp mem).1
  have result : (old ++ [g.nextId+0,g.nextId+1,g.nextId+2,g.nextId+3]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨uniq,by simp [List.nodup_cons],?_⟩
    intro i hi j hj
    have := lo i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    omega
  rcases kind with rfl | rfl <;> cases selected <;> simpa only [contract,List.map_append] using result

/-- An endpoint permutation from the concrete contraction to the explicit
    boundary routing and four grid wires preserves physical regularity. -/
theorem reg_after (reg : Regular g) (_act : ActiveAt nativeSignature g p n a .dupNeg)
    (kind : a = .dupPos ∨ a = .lam) (selected : nativeRhs false a .dupNeg = some rhs)
    (perm : (ends (contract nativeSignature g p n a .dupNeg rhs).wires).Perm (ends (model g p n a))) :
    Regular (contract nativeSignature g p n a .dupNeg rhs) := by
  let exterior := g.wires.filterMap (routedEdge (route a p n g.nextId))
  have split : ends (model g p n a) = ends exterior ++ ends (gridWires g.nextId) := List.flatMap_append
  have uniq : (ends exterior).Nodup := by
    have sub := decoded_sublist g.wires (fun e mem u h => inverse_on_ends (a := a) (p := p) (n := n) reg mem h)
    have nd := reg.unique.sublist sub
    exact (List.pairwise_map.mp nd).imp fun neq eq => neq (congrArg _ eq)
  refine ⟨nodes_after reg kind selected,perm.symm.nodup ?_,?_⟩
  · rw [split]
    apply List.nodup_append.mpr
    refine ⟨uniq,grid_unique _,?_⟩
    rintro e ext d inside rfl
    obtain ⟨j,k,_,pos,_,rfl⟩ := grid_end inside
    obtain ⟨src,mem,hit⟩ := end_preimage ext
    rcases routed_port hit with ⟨rfl,_,_⟩ | ⟨_,_,_,zero⟩
    · obtain ⟨_,m,_⟩ := reg.declared mem
      have := g.lt_nextId_of_mem m
      omega
    · omega
  · intro i k h
    have member := perm.mem_iff.mp h
    rw [split] at member
    have fresh (j : Nat) (small : j < 4) (idEq : i = g.nextId+j) (slot : k ≤ 2) :
        ∃ t, (i,t) ∈ (contract nativeSignature g p n a .dupNeg rhs).nodes ∧ k ≤ t.aux.length := by
      obtain ⟨t,m,arity⟩ := new_node kind selected small
      exact ⟨t,FanExchangeGraph.contract_member.mpr (.inr ⟨j,m,idEq⟩),Nat.le_trans slot arity⟩
    rcases List.mem_append.mp member with ext | grid
    · obtain ⟨src,mem,hit⟩ := end_preimage ext
      rcases routed_port hit with ⟨rfl,hp,hn⟩ | ⟨j,small,idEq,rfl⟩
      · obtain ⟨t,m,bound⟩ := reg.declared mem
        exact ⟨t,contract_retains_node m hp hn,bound⟩
      · exact fresh j small idEq (by decide)
    · obtain ⟨j,s,small,_,bound,eq⟩ := grid_end grid
      obtain ⟨idEq,rfl⟩ := Endpoint.port.inj eq
      exact fresh j small idEq bound

end S8S10.FanNativeWires
