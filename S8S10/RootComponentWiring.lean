import S8S10.RootComponentProjection
import S8S10.ContractWirePath

namespace S8S10.PortOrigin.RootComponentProjection

open LampingReadbackConstruction LampingReadbackConstruction.Component

/-- Exactly the physical endpoints represented by the typed AG endpoint
    type: one output, and every declared socket of each retained row. -/
def Socket (c : Component K) : Endpoint → Prop
  | .pin i => i = 0
  | .port n s => ∃ i : Fin c.rows.length, i.val = n ∧ s ≤ (tag c.rows[i]).aux.length

private theorem slot_inj (t : Tag) (h : demand t = false) : Function.Injective (slot t) := by
  cases t <;> intro p q eq <;> first
    | contradiction
    | (cases p <;> cases q <;> rfl)
    | (rcases p with u | b <;> rcases q with v | d <;>
       first | cases u <;> cases v <;> trivial | cases u <;> cases d <;> trivial |
               cases b <;> cases v <;> trivial | cases b <;> cases d <;> trivial)

private theorem slot_valid (t : Tag) (h : demand t = false) (p : Lamping.AG.Port (kind t)) :
    slot t p ≤ t.aux.length := by
  cases t <;> first | contradiction | (cases p <;> decide) |
    (rcases p with u | b <;> first | cases u <;> decide | cases b <;> decide)

private theorem slot_onto (t : Tag) (h : demand t = false) (s : Nat) (hs : s ≤ t.aux.length) :
    ∃ p, slot t p = s := by
  have b : t.aux.length ≤ 2 := by cases t <;> decide
  have casesS : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  cases t <;> rcases casesS with rfl | rfl | rfl <;> first
    | contradiction | exact ⟨(),rfl⟩ | exact ⟨.inl (),rfl⟩ | exact ⟨.inr false,rfl⟩ |
      exact ⟨.inr true,rfl⟩ | simp [Tag.aux] at hs

private theorem demand_width {t : Tag} (h : demand t = true) : t.aux.length = 1 := by
  cases t <;> first | rfl | contradiction

theorem physical_injective [DecidableEq K] (c : Component K) : Function.Injective c.physical := by
  intro x y eq
  rcases x with ⟨n,p⟩ | (u | ⟨v,b⟩) <;> rcases y with ⟨m,q⟩ | (w | ⟨z,d⟩)
  · obtain ⟨idx,s⟩ := Endpoint.port.inj eq
    have same : n = m := Subtype.ext (Fin.ext idx)
    subst m
    have samePort := slot_inj _ n.property s
    cases samePort; rfl
  · cases w; contradiction
  · have same := Fin.ext (Endpoint.port.inj eq).1
    have impossible : false = true := n.property.symm.trans (by rw [same]; exact z.property)
    contradiction
  · cases u; contradiction
  · cases u; cases w; rfl
  · cases u; contradiction
  · have same := Fin.ext (Endpoint.port.inj eq).1
    have impossible : true = false := v.property.symm.trans (by rw [same]; exact m.property)
    contradiction
  · cases w; contradiction
  · obtain ⟨idx,s⟩ := Endpoint.port.inj eq
    have same : v = z := Subtype.ext (Fin.ext idx)
    subst z
    cases b <;> cases d <;> first | rfl | contradiction

theorem physical_socket [DecidableEq K] (c : Component K) (e : End c) : Socket c (c.physical e) := by
  rcases e with ⟨n,p⟩ | (⟨⟩ | ⟨v,b⟩)
  · exact ⟨n.val,rfl,slot_valid _ n.property p⟩
  · rfl
  · exact ⟨v.val,rfl,by rw [demand_width v.property]; cases b <;> decide⟩

theorem socket_physical [DecidableEq K] {c : Component K} (h : Socket c e) : ∃ p : End c, c.physical p = e := by
  cases e with
  | pin i => change i = 0 at h; subst i; exact ⟨.inr (.inl ()),rfl⟩
  | port n k =>
    obtain ⟨i,rfl,le⟩ := h
    cases d : demand (tag c.rows[i]) with
    | false =>
      obtain ⟨s,rfl⟩ := slot_onto _ d k le
      exact ⟨.inl ⟨⟨i,d⟩,s⟩,rfl⟩
    | true =>
      rw [demand_width d] at le
      have small : k = 0 ∨ k = 1 := by omega
      rcases small with rfl | rfl
      · exact ⟨.inr (.inr (⟨i,d⟩,false)),rfl⟩
      · exact ⟨.inr (.inr (⟨i,d⟩,true)),rfl⟩

private theorem mate_at [DecidableEq K] {c : Component K} {e p : End c}
    (wire : c.neighbor (c.physical e) = some (c.physical p)) : c.mate e = p := by
  have existsMatch : ∃ x ∈ (Lamping.Graph.FiniteNames.all : List (End c)), (c.physical x == c.physical p) = true :=
    ⟨p,Lamping.Graph.FiniteNames.complete _,beq_self_eq_true _⟩
  have hit := List.find?_isSome.mpr existsMatch
  cases pick : (Lamping.Graph.FiniteNames.all : List (End c)).find? (fun x => c.physical x == c.physical p) with
  | none => simp [pick] at hit
  | some q =>
    have eq := physical_injective c (beq_iff_eq.mp (List.find?_some (p := fun x => c.physical x == c.physical p) pick))
    simpa [mate,actualMate?,wire,pick] using eq

/-- The executable port check accepts whenever the physical neighbour
    map pairs every declared socket with a distinct socket and back. -/
theorem checked_of_wires [DecidableEq K] {c : Component K}
    (labs : ∀ r ∈ c.rows, r.label.isSome = true)
    (pair : ∀ e, Socket c e → ∃ p, Socket c p ∧ c.neighbor e = some p ∧
      c.neighbor p = some e ∧ e ≠ p) : c.checked = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr labs,List.all_eq_true.mpr ?_⟩
  intro e _
  obtain ⟨p,s,w,back,ne⟩ := pair _ (physical_socket c e)
  obtain ⟨q,rfl⟩ := socket_physical s
  exact decide_eq_true ⟨by rw [mate_at w,mate_at back],by
    rw [mate_at w]; exact fun eq => ne (congrArg c.physical eq.symm)⟩

def RawSocket (g : Net Tag) : Endpoint → Prop
  | .pin i => i = 0
  | .port n s => ∃ t, (n,t) ∈ g.nodes ∧ s ≤ t.aux.length

private theorem in_inventory (h : RawSocket g e) :
    e ∈ (g.portList nativeSignature [pol]).map Prod.fst := by
  rw [ContractInventory.keys]
  cases e with
  | pin i => change i = 0 at h; subst i; exact List.mem_append_left _ (by simp [ContractInventory.pins])
  | port n s =>
    obtain ⟨t,live,le⟩ := h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(n,t),live,
      List.mem_map.mpr ⟨s,List.mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩⟩)

theorem connected (wf : g.WellFormed nativeSignature [pol]) (decl : RawSocket g e) :
    ∃ d, g.HasWire e d := by
  have mem := (ContractInventory.declared_ends wf).mem_iff.mpr (in_inventory decl)
  obtain ⟨⟨a,b⟩,hit,ends⟩ := List.mem_flatMap.mp mem
  change e ∈ [a,b] at ends
  rcases List.mem_cons.mp ends with rfl | tail
  · exact ⟨b,Or.inl hit⟩
  · have eq := List.mem_singleton.mp tail
    subst b
    exact ⟨a,Or.inr hit⟩

theorem raw_socket_image (reg : FanNativeWires.Regular g) (key : Nat → Tag → K)
    (vis : Visible g e) (decl : RawSocket g e) :
    Socket (part g key) (renameEndpoint (index (names g)) e) := by
  cases e with
  | pin i => exact vis
  | port n s =>
    obtain ⟨t,mem,le⟩ := decl
    have lookup := row_at key vis.1
    obtain ⟨lt,atRow⟩ := List.getElem?_eq_some_iff.mp lookup
    refine ⟨⟨_,lt⟩,rfl,?_⟩
    have lab : (row g key n).label = some (t,key n t) := by
      change nodeLabel (mark g key) n = _
      rw [label_mark,ReadbackSockets.label_of_mem reg mem]; rfl
    simpa [atRow,tag,lab] using le

theorem socket_has_source (reg : FanNativeWires.Regular g) (key : Nat → Tag → K)
    (decl : Socket (part g key) e) :
    ∃ z, Visible g z ∧ RawSocket g z ∧ renameEndpoint (index (names g)) z = e := by
  cases e with
  | pin i => exact ⟨.pin i,decl,decl,rfl⟩
  | port j s =>
    obtain ⟨i,rfl,le⟩ := decl
    have bound : i.val < (names g).length := by simpa only [rows_eq,List.length_map] using i.isLt
    let n := (names g)[i.val]
    have seen : n ∈ names g := List.getElem_mem _
    have num : index (names g) n = i.val :=
      (List.getElem?_inj bound (discovered reg).2.2.1
        ((List.getElem?_eq_getElem bound).trans (row_name seen).symm)).symm
    obtain ⟨⟨id,t⟩,mem,eq⟩ := List.mem_map.mp ((discovered reg).2.1 seen)
    change id = n at eq
    subst id
    have same := row_at key seen
    rw [num,List.getElem?_eq_getElem i.isLt] at same
    have lab : (row g key n).label = some (t,key n t) := by
      change nodeLabel (mark g key) n = _
      rw [label_mark,ReadbackSockets.label_of_mem reg mem]; rfl
    have width : s ≤ t.aux.length := by simpa [Option.some.inj same,tag,lab] using le
    have cap : t.aux.length ≤ 2 := by cases t <;> decide
    exact ⟨.port n s,⟨seen,by omega⟩,⟨t,mem,width⟩,by simp [renameEndpoint,num]⟩

private theorem rename_injective {f : Nat → Nat} (inj : Function.Injective f) :
    Function.Injective (renameEndpoint f) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [renameEndpoint,inj.eq_iff]

/-- Native well-formedness implies acceptance of the executable Lamping
    port check. This covers cycles and disconnected components and imposes
    no condition on fan keys, well-scoped walks, or termination. -/
theorem checked [DecidableEq K] (wf : g.WellFormed nativeSignature [pol]) (key : Nat → Tag → K) :
    (part g key).checked = true := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  apply checked_of_wires
  · intro r h
    obtain ⟨_,_,_,_,_,lab⟩ := rows_live reg key h
    simp [lab]
  · intro e h
    obtain ⟨raw,vis,decl,rfl⟩ := socket_has_source reg key h
    obtain ⟨d,w⟩ := connected wf decl
    have forward := ReadbackSockets.mate_of_wire reg w
    have backward := ReadbackSockets.mate_of_wire reg w.symm
    have seen := target_visible wf vis forward
    have dest : RawSocket g d := by
      cases d with
      | pin => exact seen
      | port n s => exact reg.declared (FanNativeWires.end_of_wire w.symm)
    exact ⟨_,raw_socket_image reg key seen dest,by rw [neighbor wf key vis,forward]; rfl,
      by rw [neighbor wf key seen,backward]; rfl,fun eq =>
        ContractWirePath.no_loop reg.unique ((rename_injective (index_injective _) eq) ▸ w)⟩

end S8S10.PortOrigin.RootComponentProjection
