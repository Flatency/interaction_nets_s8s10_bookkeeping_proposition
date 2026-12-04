import S8S10.ContractWellFormed
import S8S10.ContractPresentation
import S8S10.SocketConnectivity

namespace S8S10.ContractWirePath

open ContractWire ContractWire.Connectivity
open FanNativeWires (ends deg)
open ContractInventory (frame patch joint_count)
open RepresentativeFire (Names)

def staged (sig : Signature α) (g : Net α) (i j : Nat) (a : α) (rhs : Net α) :=
  frame g i j (sig.aux a).length ++ patch g.nextId rhs

theorem ends_unique {g : Net α} (wf : g.WellFormed sig boundary) : (ends g.wires).Nodup := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq] at wf
  exact wf.1.1.2

theorem no_loop {g : Net α} (nd : (ends g.wires).Nodup) (h : g.HasWire e e) : False := by
  obtain ⟨before,after,ws⟩ := List.append_of_mem (h.elim id id)
  have sub : [e,e].Sublist (ends g.wires) := by
    rw [ws]
    simp only [ends,List.flatMap_append,List.flatMap_cons]
    exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)
  simpa using nd.sublist sub

/-- For a typed replacement, a physical wire after gluing is precisely a
    nontrivial connection between its two exterior ports in the unglued
    context and patch. Boundary wires and garbage are included. -/
theorem hasWire_iff {g rhs : Net α} (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b)
    (typed : ValidRHS sig a b rhs) (u v : Endpoint) :
    (contract sig g i j a b rhs).HasWire u v ↔
      u ≠ v ∧ Walk (staged sig g i j a rhs) (.outer u) (.outer v) := by
  let n := (sig.aux a).length + (sig.aux b).length
  let ws := staged sig g i j a rhs
  have two (k : Nat) : deg (.socket k) ws = if k < n then 2 else 0 := by
    have add (x : Joint) (a b : List Link) : deg x (a ++ b) = deg x a + deg x b := by
      simp [joint_count,ContractInventory.jointEnds,List.flatMap_append]
    simp only [ws,staged,add,ContractInventory.frame_socket input active,ContractInventory.patch_socket typed,n]
    split <;> decide
  have nd := ends_unique (contract_wellFormed input active typed)
  have exterior (e : Endpoint) : deg (.outer e) ws ≤ 1 := by
    rw [← glued_endpoint_count two e]
    exact List.nodup_iff_count.mp nd e
  have sockets (k : Nat) : deg (.socket k) ws = if k ∈ List.range n then 2 else 0 := by simpa using two k
  have iff (ne : u ≠ v) := glued_wire_iff (List.range n) List.nodup_range sockets exterior ne
  constructor
  · intro wire
    have ne : u ≠ v := fun h => no_loop nd (h ▸ wire)
    exact ⟨ne,(iff ne).mp wire⟩
  · rintro ⟨ne,path⟩
    exact (iff ne).mpr path

private def outerLink (w : Wire) : Link := (.outer w.1,.outer w.2)
private def key (w : Wire) := FanNativeWires.pack (outerLink w)

private theorem key_eq {u v : Wire} (h : key u = key v) : u = v ∨ u = v.swap := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  rcases ContractPresentation.pack_cases h with eq|eq <;>
    simp [outerLink] at eq <;> simp_all

private theorem key_mem {ws : List Wire} (u v : Endpoint) :
    key (u,v) ∈ ws.map key ↔ (u,v) ∈ ws ∨ (v,u) ∈ ws := by
  constructor
  · intro h
    obtain ⟨w,live,eq⟩ := List.mem_map.mp h
    rcases key_eq eq with rfl|rfl
    · exact .inl live
    · exact .inr live
  · rintro (h|h)
    · exact List.mem_map_of_mem h
    · exact List.mem_map.mpr ⟨(v,u),h,FanNativeWires.flip ..⟩

private theorem keys_unique (ws : List Wire) (nd : (ends ws).Nodup) : (ws.map key).Nodup := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    obtain ⟨u,v⟩ := w
    have all : (u :: v :: ends rest).Nodup := nd
    obtain ⟨noU,tail⟩ := List.nodup_cons.mp all
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (List.nodup_cons.mp tail).2⟩
    intro repeated
    have edge := (key_mem u v).mp repeated
    have hit := FanNativeWires.end_of_wire (g := (⟨[],rest⟩ : Net Unit)) edge
    exact noU (.tail _ hit)

private theorem leave_outer (ws : List Wire) : (ws.map outerLink).filterMap leave = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simpa only [List.map_cons,List.filterMap_cons,outerLink,leave] using congrArg (w :: ·) ih

/-- Extensionality of linear wire tables in the presentation quotient.
    Wire multiplicity is recovered from endpoint linearity. -/
theorem graphOf_eq_of_wires {g h : Net α} (nd : (ends g.wires).Nodup) (nd' : (ends h.wires).Nodup)
    (nodes : g.nodes.Perm h.nodes) (wire : ∀ e d, g.HasWire e d ↔ h.HasWire e d) : graphOf g = graphOf h := by
  classical
  have same (k : FanNativeWires.EdgeClass) : k ∈ g.wires.map key ↔ k ∈ h.wires.map key := by
    constructor
    · intro m
      obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp m
      exact (key_mem u v).mpr ((wire u v).mp (Or.inl mem))
    · intro m
      obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp m
      exact (key_mem u v).mpr ((wire u v).mpr (Or.inl mem))
  have perm : (g.wires.map key).Perm (h.wires.map key) := by
    apply List.perm_iff_count.mpr
    intro k
    simp only [(keys_unique _ nd).count,(keys_unique _ nd').count,same]
  have cong : FanNativeWires.Cong (g.wires.map outerLink) (h.wires.map outerLink) := by
    simpa only [FanNativeWires.Cong,List.map_map,Function.comp_def,key] using perm
  have equality := ContractPresentation.leave_graph h.nodes [] cong
  simp only [List.nil_append,leave_outer] at equality
  have reorder : graphOf g = graphOf ⟨h.nodes,g.wires⟩ :=
    Quot.sound (Presentation.order (h := ⟨h.nodes,g.wires⟩) nodes .rfl)
  exact reorder.trans equality

private theorem endpoint_inverse (f inv : Nat → Nat) (left : ∀ i, inv (f i) = i) (e : Endpoint) :
    renameEndpoint inv (renameEndpoint f e) = e := by cases e <;> simp [renameEndpoint,left]

private theorem renamed_iff {g : Net α} (f : Names) (u v : Endpoint) :
    (g.renameNodes f.name).HasWire u v ↔ g.HasWire (renameEndpoint f.undo u) (renameEndpoint f.undo v) := by
  have one (u v : Endpoint) : (u,v) ∈ (g.renameNodes f.name).wires ↔
      (renameEndpoint f.undo u,renameEndpoint f.undo v) ∈ g.wires := by
    constructor
    · intro m
      obtain ⟨⟨a,b⟩,live,eq⟩ := List.mem_map.mp m
      cases eq
      simpa only [endpoint_inverse _ _ f.left] using live
    · intro m
      exact List.mem_map.mpr ⟨_,m,by simp only [endpoint_inverse _ _ f.right]⟩
  exact or_congr (one u v) (one v u)

theorem graphOf_eq_of_names {g h : Net α} (f : Names) (left : g.WellFormed sig boundary)
    (right : h.WellFormed sig boundary) (nodes : (g.renameNodes f.name).nodes.Perm h.nodes)
    (wire : ∀ u v, g.HasWire u v ↔ h.HasWire (renameEndpoint f.name u) (renameEndpoint f.name v)) :
    graphOf g = graphOf h := by
  have inv := endpoint_inverse _ _ f.left
  have inj : Function.Injective (renameEndpoint f.name) := fun _ _ eq =>
    by simpa only [inv] using congrArg (renameEndpoint f.undo) eq
  have nd : (ends (g.renameNodes f.name).wires).Nodup := by
    have map : ends (g.renameNodes f.name).wires = (ends g.wires).map (renameEndpoint f.name) := by
      simp [ends,Net.renameNodes,List.flatMap_map,List.map_flatMap]
    rw [map]
    exact (ends_unique left).map _ (fun _ _ ne eq => ne (inj eq))
  apply (graphOf_rename g _ _ f.left f.right).trans
  apply graphOf_eq_of_wires nd (ends_unique right) nodes
  intro u v
  rw [renamed_iff]
  simpa only [endpoint_inverse _ _ f.right] using wire (renameEndpoint f.undo u) (renameEndpoint f.undo v)

end S8S10.ContractWirePath
