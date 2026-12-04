import S8S10.SocketIncidence
import S8S10.ReachableNodeIds
import S8S10.Persistence

namespace S8S10.ContractInventory

open FanNativeWires (ends deg)
open ContractWire

def frame (g : Net α) (i j width : Nat) := g.wires.filterMap (both (oldEnd i j width))
def patch (base : Nat) (rhs : Net α) := rhs.wires.map fun (u,v) => (newEnd base u,newEnd base v)
def jointEnds (ws : List Link) := ws.flatMap fun (u,v) => [u,v]
def pins (n : Nat) := (List.range n).map Endpoint.pin
def slots (sig : Signature α) (v : Nat × α) :=
  (List.range ((sig.aux v.2).length + 1)).map (Endpoint.port v.1)
def residents (i j : Nat) (g : Net α) := g.nodes.filter (fun n => n.1 != i && n.1 != j)
def freshNodes (base : Nat) (rhs : Net α) := rhs.nodes.map fun (n,t) => (base+n,t)
def sockets (n : Nat) := (List.range n).map Joint.socket

private theorem indices (xs : List α) (f : Nat → β) :
    xs.zipIdx.map (fun z => f z.2) = (List.range xs.length).map f := by
  rw [show xs.zipIdx.map (fun z => f z.2) = (xs.zipIdx.map Prod.snd).map f by rw [List.map_map]; rfl]
  simp [List.zipIdx_map_snd,List.range_eq_range']

theorem keys (sig : Signature α) (boundary : List Polarity) (g : Net α) :
    (g.portList sig boundary).map Prod.fst = pins boundary.length ++ g.nodes.flatMap (slots sig) := by
  simp only [Net.portList,List.map_append,List.map_map,List.map_flatMap,Function.comp_def]
  rw [indices]
  congr 1
  apply congrArg (fun f => g.nodes.flatMap f)
  funext node
  obtain ⟨n,t⟩ := node
  change (sig.principal t :: sig.aux t).zipIdx.map (fun z => Endpoint.port n z.2) = _
  exact indices _ _

private theorem map_unique {xs : List α} (f : α → β) (inj : Function.Injective f) (nd : xs.Nodup) :
    (xs.map f).Nodup := nd.map f (fun _ _ nei eq => nei (inj eq))

private theorem slots_mem {ns : List (Nat × α)} (mem : e ∈ ns.flatMap (slots sig)) :
    ∃ n ∈ ns.map Prod.fst, ∃ k, e = .port n k := by
  obtain ⟨⟨n,t⟩,live,atSlot⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp atSlot
  exact ⟨n,List.mem_map_of_mem live,k,rfl⟩

private theorem slots_nodup (sig : Signature α) (ns : List (Nat × α)) (ids : (ns.map Prod.fst).Nodup) :
    (ns.flatMap (slots sig)).Nodup := by
  induction ns with
  | nil => simp
  | cons node ns ih =>
    obtain ⟨n,t⟩ := node
    obtain ⟨fresh,other⟩ := List.nodup_cons.mp ids
    apply List.nodup_append.mpr
    refine ⟨map_unique _ (fun _ _ eq => (Endpoint.port.inj eq).2) List.nodup_range,ih other,?_⟩
    intro u hu v hv eq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,live,s,rfl⟩ := slots_mem hv
    cases eq
    exact fresh live

theorem keys_nodup (sig : Signature α) (boundary : List Polarity) (g : Net α)
    (ids : (g.nodes.map Prod.fst).Nodup) : ((g.portList sig boundary).map Prod.fst).Nodup := by
  rw [keys]
  refine List.nodup_append.mpr ⟨map_unique Endpoint.pin (fun _ _ => Endpoint.pin.inj) List.nodup_range,
    slots_nodup _ _ ids,?_⟩
  intro u hu v hv eq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨n,_,s,rfl⟩ := slots_mem hv
  cases eq

private theorem lookup_mem {l : List (Endpoint × Polarity)} (h : l.lookup k = some v) :
    k ∈ l.map Prod.fst := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem declared_ends {g : Net α} (wf : g.WellFormed sig boundary) :
    (ends g.wires).Perm ((g.portList sig boundary).map Prod.fst) := by
  have ids := ReachableNodeIds.of_wellFormed wf
  have nd := keys_nodup sig boundary g ids
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq] at wf
  have uniq : (ends g.wires).Nodup := wf.1.1.2
  have same (e : Endpoint) : e ∈ ends g.wires ↔ e ∈ (g.portList sig boundary).map Prod.fst := by
    constructor
    · intro mem
      obtain ⟨⟨u,v⟩,edge,located⟩ := List.mem_flatMap.mp mem
      let ps := g.portList sig boundary
      have h := List.all_eq_true.mp wf.2 (u,v) edge
      change (match ps.lookup u, ps.lookup v with
        | some p,some q => p.flip == q | _,_ => false) = true at h
      cases left : ps.lookup u <;> cases right : ps.lookup v <;> simp [left,right] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at located
      rcases located with rfl|rfl
      · exact lookup_mem left
      · exact lookup_mem right
    · intro mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      exact List.contains_iff_mem.mp (List.all_eq_true.mp wf.1.2 _ hp)
  apply List.perm_iff_count.mpr
  intro e
  simp only [uniq.count,nd.count,same]

private theorem pull {ns : List (Nat × α)} (ids : (ns.map Prod.fst).Nodup) (h : (i,a) ∈ ns) :
    ns.Perm ((i,a) :: ns.filter (fun v => v.1 != i)) := by
  induction ns with
  | nil => cases h
  | cons v ns ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp h with rfl | mem
    · have unchanged : ns.filter (fun v => v.1 != i) = ns := by
        apply List.filter_eq_self.mpr
        intro v live
        simp only [bne_iff_ne]
        have member := List.mem_map_of_mem (f := Prod.fst) live
        intro eq
        rw [eq] at member
        exact fresh member
      simp [unchanged]
    · have ne : v.1 ≠ i := fun eq => fresh (eq ▸ List.mem_map_of_mem (f := Prod.fst) mem)
      simp [ne]
      exact ((ih tail mem).cons _).trans (.swap ..)

theorem ordered {g : Net α} (ids : (g.nodes.map Prod.fst).Nodup)
    (active : ActiveAt sig g i j a b) :
    g.nodes.Perm ((i,a) :: (j,b) :: residents i j g) := by
  obtain ⟨apart,pos,neg,_⟩ := active
  have first := pull ids pos
  have rest := pull (ns := g.nodes.filter (fun v => v.1 != i)) (ids.sublist (List.filter_sublist.map _)) (List.mem_filter.mpr
    ⟨neg,show (j != i) = true by simp [Ne.symm apart]⟩)
  apply first.trans
  apply List.Perm.cons
  simpa [residents,List.filter_filter,Bool.and_comm] using rest

private theorem old_none (i j width : Nat) (e : Endpoint) :
    oldEnd i j width e = none ↔ e = .port i 0 ∨ e = .port j 0 := by
  cases e with
  | pin => simp [oldEnd]
  | port n k =>
    by_cases hi : n = i <;> by_cases hj : n = j <;> cases k <;> simp_all [oldEnd]

private theorem joint_filter (ws : List Wire) (f : Endpoint → Option Joint)
    (matched : ∀ w ∈ ws, f w.1 = none ↔ f w.2 = none) :
    jointEnds (ws.filterMap (both f)) = (ends ws).filterMap f := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    have head := matched _ (.head _)
    have tail := ih (fun w h => matched w (.tail _ h))
    change f u = none ↔ f v = none at head
    cases hu : f u <;> cases hv : f v <;> simp [jointEnds,ends,both,hu,hv] at head ⊢ <;>
      exact tail

private theorem frame_physical (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b) :
    jointEnds (frame g i j width) = (ends g.wires).filterMap (oldEnd i j width) := by
  have uniq : (ends g.wires).Nodup :=
    (keys_nodup _ _ _ (ReachableNodeIds.of_wellFormed input)).perm (declared_ends input).symm
  have principal := active.2.2.2.2.2
  have other {u v} (edge : g.HasWire u v) (bad : u = .port i 0 ∨ u = .port j 0) :
      v = .port i 0 ∨ v = .port j 0 := by
    rcases bad with rfl|rfl
    · exact .inr (unique_mate uniq edge principal)
    · exact .inl (unique_mate uniq edge principal.symm)
  apply joint_filter
  rintro ⟨u,v⟩ h
  simp only [old_none]
  exact ⟨other (Or.inl h),other (Or.inr h)⟩

def exterior (sig : Signature α) (boundary : List Polarity) (g : Net α) (i j : Nat) :=
  pins boundary.length ++ (residents i j g).flatMap (slots sig)

private theorem filter_congr {f f' : α → Option β} (xs : List α) (same : ∀ x ∈ xs, f x = f' x) :
    xs.filterMap f = xs.filterMap f' := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,same x (.head _),ih (fun y h => same y (.tail _ h))]

theorem frame_ends {g : Net α} (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b) :
    (jointEnds (frame g i j (sig.aux a).length)).Perm
      (sockets ((sig.aux a).length + (sig.aux b).length) ++ (exterior sig boundary g i j).map Joint.outer) := by
  let f := oldEnd i j (sig.aux a).length
  let kept := residents i j g
  have original := declared_ends input
  rw [keys] at original
  have reorder := ((ordered (ReachableNodeIds.of_wellFormed input) active).flatMap_right (slots sig)).append_left
    (pins boundary.length)
  have rest : (kept.flatMap (slots sig)).filterMap f = (kept.flatMap (slots sig)).map Joint.outer := by
    rw [← List.filterMap_eq_map' (f := Joint.outer)]
    apply filter_congr
    intro e he
    obtain ⟨n,mem,k,rfl⟩ := slots_mem he
    obtain ⟨⟨x,t⟩,live,rfl⟩ := List.mem_map.mp mem
    have hs : x ≠ i ∧ x ≠ j := by simpa using (List.mem_filter.mp live).2
    obtain ⟨hi,hj⟩ := hs
    simp [f,oldEnd,hi,hj]
  have positive : (slots sig (i,a)).filterMap f = sockets (sig.aux a).length := by
    simp [slots,f,List.range_succ_eq_map,List.filterMap_map,Function.comp_def,oldEnd,sockets]
  have negative : (slots sig (j,b)).filterMap f =
      ((List.range (sig.aux b).length).map (fun k => Joint.socket ((sig.aux a).length + k))) := by
    simp [slots,f,List.range_succ_eq_map,List.filterMap_map,Function.comp_def,oldEnd,Ne.symm active.1]
  have boundaryMap : (pins boundary.length).filterMap f = (pins boundary.length).map Joint.outer := by
    simp [pins,List.filterMap_map,Function.comp_def,f,oldEnd]
  rw [frame_physical input active]
  refine ((original.trans reorder).filterMap f).trans ?_
  change ((pins boundary.length ++ (slots sig (i,a) ++ (slots sig (j,b) ++ kept.flatMap (slots sig)))).filterMap f).Perm _
  rw [List.filterMap_append,List.filterMap_append,List.filterMap_append,boundaryMap,positive,negative,rest]
  unfold exterior
  rw [List.map_append,show sockets ((sig.aux a).length + (sig.aux b).length) = _ from
    congrArg (List.map Joint.socket) List.range_add,List.map_append,List.map_map]
  simp only [Function.comp_def]
  simpa only [← List.append_assoc] using ((List.perm_append_comm
    (l₁ := (pins boundary.length).map Joint.outer) (l₂ := sockets (sig.aux a).length ++
      (List.range (sig.aux b).length).map (fun k => Joint.socket ((sig.aux a).length+k)))).append_right
      ((kept.flatMap (slots sig)).map Joint.outer))

private theorem patch_physical (base : Nat) (ws : List Wire) :
    jointEnds (ws.map fun (u,v) => (newEnd base u,newEnd base v)) = (ends ws).map (newEnd base) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => obtain ⟨u,v⟩ := w; simpa [jointEnds,ends] using ih

theorem patch_ends {rhs : Net α} (typed : ValidRHS sig a b rhs) (base : Nat) :
    (jointEnds (patch base rhs)).Perm (sockets ((sig.aux a).length + (sig.aux b).length) ++
      ((freshNodes base rhs).flatMap (slots sig)).map Joint.outer) := by
  have h := declared_ends typed
  rw [keys] at h
  rw [patch,patch_physical]
  apply (h.map (newEnd base)).trans
  apply List.Perm.of_eq
  simp [pins,sockets,rhsBoundary,freshNodes,List.map_flatMap,List.flatMap_map,slots,List.map_map,Function.comp_def,newEnd]

/-- Every declaration after allocation comes either from the surviving
    context (including the external pins) or from a fresh RHS node. -/
theorem keys_contract (sig : Signature α) (boundary : List Polarity) (g rhs : Net α)
    (i j : Nat) (a b : α) :
    ((contract sig g i j a b rhs).portList sig boundary).map Prod.fst =
    exterior sig boundary g i j ++ (freshNodes g.nextId rhs).flatMap (slots sig) := by
  rw [keys]
  change pins boundary.length ++ ((residents i j g) ++ freshNodes g.nextId rhs).flatMap (slots sig) = _
  simp [exterior,List.flatMap_append,List.append_assoc]

theorem joint_count (x : Joint) (ws : List Link) : deg x ws = (jointEnds ws).count x := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    simp [deg,jointEnds,List.count_cons] at ih ⊢
    omega

private theorem count_image [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β)
    (inj : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).count (f x) = xs.count x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases eq : a = x
    · simp [eq,ih]
    · have ne : f a ≠ f x := fun h => eq (inj h)
      simp [eq,ne,ih]

private theorem socket_count {outside : List Endpoint} (perm : (jointEnds ws).Perm (sockets width ++ outside.map Joint.outer)) (k : Nat) :
    deg (.socket k) ws = if k < width then 1 else 0 := by
  rw [joint_count,perm.count_eq,List.count_append]
  have absent : Joint.socket k ∉ outside.map Joint.outer := by simp
  simp [sockets,count_image Joint.socket (fun _ _ => Joint.socket.inj),List.count_eq_zero_of_not_mem absent,List.count_range]

private theorem outer_count {outside : List Endpoint} (perm : (jointEnds ws).Perm (sockets width ++ outside.map Joint.outer)) (e : Endpoint) :
    deg (.outer e) ws = outside.count e := by
  rw [joint_count,perm.count_eq,List.count_append]
  have absent : Joint.outer e ∉ sockets width := by simp [sockets]
  simp [count_image Joint.outer (fun _ _ => Joint.outer.inj),List.count_eq_zero_of_not_mem absent]

theorem frame_socket {g : Net α} (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b)
    (k : Nat) : deg (.socket k) (frame g i j (sig.aux a).length) =
      if k < (sig.aux a).length + (sig.aux b).length then 1 else 0 :=
  socket_count (frame_ends input active) k

theorem patch_socket {rhs : Net α} (typed : ValidRHS sig a b rhs) (base k : Nat) :
    deg (.socket k) (patch base rhs) = if k < (sig.aux a).length + (sig.aux b).length then 1 else 0 :=
  socket_count (patch_ends typed base) k

private theorem deg_append (x : Joint) (xs ys : List Link) : deg x (xs ++ ys) = deg x xs + deg x ys := by
  simp [joint_count,jointEnds,List.flatMap_append]

/-- Exact inventory of the complete, executable contractum. Old-to-old
    and pin-to-pin patch wires use exactly the same splicing proof. -/
theorem contract_ends {g rhs : Net α} (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b)
    (typed : ValidRHS sig a b rhs) :
    (ends (contract sig g i j a b rhs).wires).Perm (((contract sig g i j a b rhs).portList sig boundary).map Prod.fst) := by
  apply List.perm_iff_count.mpr
  intro e
  let ws := frame g i j (sig.aux a).length ++ patch g.nextId rhs
  let n := (sig.aux a).length + (sig.aux b).length
  have double (k : Nat) : deg (.socket k) ws = if k < n then 2 else 0 := by
    simp only [ws,deg_append,frame_socket input active,patch_socket typed,n]
    split <;> decide
  have count := glued_endpoint_count double e
  rw [keys_contract,List.count_append]
  exact count.trans ((deg_append _ _ _).trans
    (by rw [outer_count (frame_ends input active) e,outer_count (patch_ends typed _) e]))

end S8S10.ContractInventory
