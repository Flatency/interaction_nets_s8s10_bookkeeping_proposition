import S8S10.ContractInventory
import S8S10.SocketPolarity

namespace S8S10.ContractPolarity

open ContractWire

/-- The polarity declared at one port, including the original boundary. -/
def AtSign (sig : Signature α) (boundary : List Polarity) (g : Net α) : Endpoint → Polarity → Prop
  | .pin k,p => boundary[k]? = some p
  | .port n k,p => ∃ a, (n,a) ∈ g.nodes ∧ (sig.principal a :: sig.aux a)[k]? = some p

private theorem sign_mem {sig : Signature α} {g : Net α} :
    (e,p) ∈ g.portList sig boundary ↔ AtSign sig boundary g e p := by
  constructor
  · intro h
    rcases List.mem_append.mp h with pin | obj
    · obtain ⟨⟨q,k⟩,mem,eq⟩ := List.mem_map.mp pin
      cases eq
      exact List.mem_zipIdx_iff_getElem?.mp mem
    · obtain ⟨⟨n,t⟩,node,mem⟩ := List.mem_flatMap.mp obj
      obtain ⟨⟨q,k⟩,slot,eq⟩ := List.mem_map.mp mem
      cases eq
      exact ⟨_,node,List.mem_zipIdx_iff_getElem?.mp slot⟩
  · cases e with
    | pin k =>
      intro h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(p,k),List.mem_zipIdx_iff_getElem?.mpr h,rfl⟩)
    | port n k =>
      rintro ⟨t,node,slot⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(n,t),node,List.mem_map.mpr ⟨(p,k),List.mem_zipIdx_iff_getElem?.mpr slot,rfl⟩⟩)

private theorem lookup_mem {rows : List (Endpoint × Polarity)} (h : rows.lookup e = some p) :
    (e,p) ∈ rows := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem lookup_present {rows : List (Endpoint × Polarity)} (h : (e,p) ∈ rows) :
    ∃ q, rows.lookup e = some q := by
  induction rows with
  | nil => cases h
  | cons z rows ih =>
    obtain ⟨x,q⟩ := z
    by_cases same : x = e
    · subst x; simp
    · rcases List.mem_cons.mp h with eq | mem
      · cases eq; contradiction
      · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm same)] using ih mem

private theorem unique_tag {rows : List (Nat × α)} (ids : (rows.map Prod.fst).Nodup)
    (h : (n,t) ∈ rows) (h' : (n,u) ∈ rows) : t = u := by
  induction rows with
  | nil => cases h
  | cons row rows ih =>
    obtain ⟨i,v⟩ := row
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ids
    have absent (z : α) (hz : (i,z) ∈ rows) : False :=
      fresh (List.mem_map_of_mem (f := Prod.fst) (a := (i,z)) hz)
    simp only [List.mem_cons,Prod.mk.injEq] at h h'
    grind

private theorem lookup_atSign {sig : Signature α} {g : Net α} (ids : (g.nodes.map Prod.fst).Nodup)
    (decl : AtSign sig boundary g e p) : (g.portList sig boundary).lookup e = some p := by
  obtain ⟨q,found⟩ := lookup_present (sign_mem.mpr decl)
  have other := sign_mem.mp (lookup_mem found)
  rw [found]
  cases e with
  | pin => exact other.symm.trans decl
  | port =>
    obtain ⟨t,ht,slot⟩ := decl
    obtain ⟨u,hu,slot'⟩ := other
    cases unique_tag ids ht hu
    exact slot'.symm.trans slot

private theorem wire_signs {sig : Signature α} {g : Net α} (wf : g.WellFormed sig boundary)
    (edge : (u,v) ∈ g.wires) : ∃ p, AtSign sig boundary g u p ∧ AtSign sig boundary g v p.flip := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true] at wf
  have sign := List.all_eq_true.mp wf.2 (u,v) edge
  change (match (g.portList sig boundary).lookup u, (g.portList sig boundary).lookup v with
    | some p,some q => p.flip == q | _,_ => false) = true at sign
  cases left : (g.portList sig boundary).lookup u <;>
    cases right : (g.portList sig boundary).lookup v <;> simp [left,right] at sign
  subst_vars
  exact ⟨_,sign_mem.mp (lookup_mem left),sign_mem.mp (lookup_mem right)⟩

private def jointSign (outer : Endpoint → Option Polarity) (socket : Nat → Option Polarity) :
    Joint → Option Polarity
  | .outer e => outer e
  | .socket k => socket k

private def LinksSigned (sign : Joint → Option Polarity) (ws : List Link) :=
  ∀ w ∈ ws, ∃ p, sign w.1 = some p ∧ sign w.2 = some p.flip

private theorem LinksSigned.present (h : LinksSigned sign ws)
    (mem : e ∈ Signed.jointEnds ws) : ∃ p, sign e = some p := by
  obtain ⟨w,m,atEnd⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,l,r⟩ := h _ m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atEnd
  rcases atEnd with rfl | rfl
  · exact ⟨_,l⟩
  · exact ⟨_,r⟩

private theorem join_signed {outer : Endpoint → Option Polarity} {socket : Nat → Option Polarity}
    {frame patch : List Link}
    (old : LinksSigned (jointSign outer socket) frame)
    (born : LinksSigned (jointSign outer (fun k => (socket k).map Polarity.flip)) patch)
    (oldIds : (Signed.jointEnds frame).Nodup) (newIds : (Signed.jointEnds patch).Nodup)
    (apart : ∀ e, Joint.outer e ∈ Signed.jointEnds frame → Joint.outer e ∉ Signed.jointEnds patch) :
    Signed.Polarized outer (frame ++ patch) := by
  let paint (f : Joint → Option Polarity) (e : Joint) := (f e).getD .pos
  have opposite {f ws} (h : LinksSigned f ws) : ∀ w ∈ ws, (paint f w.1).flip = paint f w.2 := by
    intro w hw
    obtain ⟨p,left,right⟩ := h _ hw
    simp [paint,left,right]
  have ext {sk ws} (h : LinksSigned (jointSign outer sk) ws) : ∀ e, Joint.outer e ∈ Signed.jointEnds ws →
      outer e = some (paint (jointSign outer sk) (.outer e)) := by
    intro e mem
    obtain ⟨p,live⟩ := h.present mem
    change outer e = some p at live
    simp [paint,jointSign,live]
  apply Signed.polarized_join _ _ oldIds newIds apart _ (opposite old) (opposite born) (ext old) (ext born)
  intro k here _
  obtain ⟨p,live⟩ := old.present here
  change socket k = some p at live
  cases p <;> simp [paint,jointSign,live,Polarity.flip]

/-- Old and freshly allocated endpoints are interpreted in the contractum.
    A socket carries the old auxiliary's sign on the frame and its dual on
    the replacement. -/
theorem polarized_from_inventory {sig : Signature α} {g rhs : Net α} {i j : Nat} {a b : α}
    (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b) (valid : ValidRHS sig a b rhs)
    (oldIds : (Signed.jointEnds (g.wires.filterMap (both (oldEnd i j (sig.aux a).length)))).Nodup)
    (newIds : (Signed.jointEnds (rhs.wires.map (fun w => (newEnd g.nextId w.1,newEnd g.nextId w.2)))).Nodup)
    (apart : ∀ e, Joint.outer e ∈ Signed.jointEnds (g.wires.filterMap (both (oldEnd i j (sig.aux a).length))) →
      Joint.outer e ∉ Signed.jointEnds (rhs.wires.map (fun w => (newEnd g.nextId w.1,newEnd g.nextId w.2)))) :
    (contract sig g i j a b rhs).polarized sig boundary = true := by
  let h := contract sig g i j a b rhs
  let outer := fun e => (h.portList sig boundary).lookup e
  let socket := fun (k : Nat) => (sig.aux a ++ sig.aux b)[k]?
  have ids := ReachableNodeIds.of_wellFormed input
  have afterIds := ReachableNodeIds.contract_nodup sig g rhs i j a b ids (ReachableNodeIds.of_wellFormed valid)
  obtain ⟨distinct,ha,hb,_⟩ := active
  have before (e : Endpoint) (p : Polarity) (sgn : AtSign sig boundary g e p) {x : Joint}
      (hit : oldEnd i j (sig.aux a).length e = some x) : jointSign outer socket x = some p := by
    cases e with
    | pin k =>
      cases hit
      exact lookup_atSign afterIds sgn
    | port n k =>
      obtain ⟨t,node,slot⟩ := sgn
      by_cases left : n = i
      · subst n
        cases unique_tag ids ha node
        cases k with
        | zero => simp [oldEnd] at hit
        | succ k =>
          simp [oldEnd] at hit
          subst x
          have sign : (sig.aux a)[k]? = some p := slot
          have bound := (List.getElem?_eq_some_iff.mp sign).choose
          simpa only [jointSign,socket,List.getElem?_append_left bound] using sign
      · by_cases right : n = j
        · subst n
          cases unique_tag ids hb node
          cases k with
          | zero => simp [oldEnd,left] at hit
          | succ k =>
            simp [oldEnd,left] at hit
            subst x
            have sign : (sig.aux b)[k]? = some p := slot
            simpa [jointSign,socket,List.getElem?_append_right (Nat.le_add_right _ _)] using sign
        · simp [oldEnd,left,right] at hit
          subst x
          exact lookup_atSign afterIds ⟨_,contract_retains_node node left right,slot⟩
  have born (e : Endpoint) (p : Polarity) (sgn : AtSign sig (rhsBoundary sig a b) rhs e p) :
      jointSign outer (fun k => (socket k).map Polarity.flip) (newEnd g.nextId e) = some p := by
    cases e with
    | pin k =>
      simpa only [AtSign,rhsBoundary,List.getElem?_map,jointSign,newEnd,socket] using sgn
    | port n k =>
      obtain ⟨t,mem,slot⟩ := sgn
      exact lookup_atSign afterIds ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨(n,t),mem,rfl⟩),slot⟩
  have old : LinksSigned (jointSign outer socket) (g.wires.filterMap (both (oldEnd i j (sig.aux a).length))) := by
    intro w mem
    obtain ⟨⟨u,v⟩,live,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨x,hx,tail⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨y,hy,how⟩ := Option.bind_eq_some_iff.mp tail
    cases how
    obtain ⟨p,left,right⟩ := wire_signs input live
    exact ⟨p,before _ _ left hx,before _ _ right hy⟩
  have fresh : LinksSigned (jointSign outer (fun k => (socket k).map Polarity.flip))
      (rhs.wires.map (fun w => (newEnd g.nextId w.1,newEnd g.nextId w.2))) := by
    rintro w m
    obtain ⟨⟨u,v⟩,live,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,left,right⟩ := wire_signs valid live
    exact ⟨p,born _ _ left,born _ _ right⟩
  exact Signed.polarized_contract boundary (join_signed old fresh oldIds newIds apart)

open ContractInventory (exterior freshNodes sockets slots)

private theorem joints_unique {outer : List Endpoint} (fresh : outer.Nodup) (arity : Nat) :
    (sockets arity ++ outer.map Joint.outer).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_range.map _ (fun _ _ h e => h (Joint.socket.inj e)),
    fresh.map _ (fun _ _ h e => h (Joint.outer.inj e)),?_⟩
  intro x hx y hy eq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  cases eq

private theorem outer_mem {v : Endpoint} {es : List Endpoint} :
    Joint.outer v ∈ sockets arity ++ es.map Joint.outer ↔ v ∈ es := by
  simp [sockets]

/-- Every surviving wire of a typed replacement connects opposite declared
    polarities. The two old auxiliary lists may be wired to each other;
    closed socket components need no surviving wire. -/
theorem contract_polarized {sig : Signature α} {g rhs : Net α} {i j : Nat} {a b : α}
    (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b) (valid : ValidRHS sig a b rhs) :
    (contract sig g i j a b rhs).polarized sig boundary = true := by
  have ids := ReachableNodeIds.contract_nodup sig g rhs i j a b
    (ReachableNodeIds.of_wellFormed input) (ReachableNodeIds.of_wellFormed valid)
  have decl := ContractInventory.keys_nodup sig boundary _ ids
  rw [ContractInventory.keys] at decl
  have split : (exterior sig boundary g i j ++ (freshNodes g.nextId rhs).flatMap (slots sig)).Nodup := by
    simpa only [contract, List.flatMap_append, ← List.append_assoc] using decl
  obtain ⟨left,right,different⟩ := List.nodup_append.mp split
  have frame := ContractInventory.frame_ends input active
  have patch := ContractInventory.patch_ends valid g.nextId
  apply polarized_from_inventory input active valid
  · exact frame.nodup_iff.mpr (joints_unique left _)
  · exact patch.nodup_iff.mpr (joints_unique right _)
  · intro e old born
    exact different e (outer_mem.mp (frame.subset old)) e (outer_mem.mp (patch.subset born)) rfl

end S8S10.ContractPolarity
