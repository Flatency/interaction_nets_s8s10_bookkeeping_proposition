import S8S10.NativeAnnSplice

/-! Polarized geometry at surviving negative entries of an ANN splice. -/
namespace S8S10.PortOrigin.NativeAnnEntryGeometry

open ContractPolarity (AtSign)
open NativeAnnCorridor (slot)

/-- The explicit endpoint-polarity predicate is exactly port-table membership. -/
theorem sign_mem : (e,p) ∈ g.portList nativeSignature bd ↔ AtSign nativeSignature bd g e p := by
  constructor
  · intro h
    rcases List.mem_append.mp h with pin | obj
    · obtain ⟨⟨q,k⟩,mem,eq⟩ := List.mem_map.mp pin
      cases eq
      exact List.mem_zipIdx_iff_getElem?.mp mem
    · obtain ⟨⟨n,t⟩,node,mem⟩ := List.mem_flatMap.mp obj
      obtain ⟨⟨q,k⟩,s,eq⟩ := List.mem_map.mp mem
      cases eq
      exact ⟨_,node,List.mem_zipIdx_iff_getElem?.mp s⟩
  · cases e with
    | pin k =>
      intro h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(p,k),List.mem_zipIdx_iff_getElem?.mpr h,rfl⟩)
    | port n k =>
      rintro ⟨t,node,s⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(n,t),node,List.mem_map.mpr ⟨(p,k),List.mem_zipIdx_iff_getElem?.mpr s,rfl⟩⟩)

/-- A well-formed physical endpoint has only one declared polarity. -/
theorem sign_unique (wf : g.WellFormed nativeSignature bd)
    (left : AtSign nativeSignature bd g e p) (right : AtSign nativeSignature bd g e q) : p = q := by
  cases e with
  | pin k => exact Option.some.inj (left.symm.trans right)
  | port n s =>
    obtain ⟨t,ht,st⟩ := left
    obtain ⟨u,hu,su⟩ := right
    have eq := (ReadbackSockets.label_of_mem (.of_wellFormed wf) ht).symm.trans
      (ReadbackSockets.label_of_mem (.of_wellFormed wf) hu)
    cases Option.some.inj eq
    exact Option.some.inj (st.symm.trans su)

private theorem lookup_mem {rows : List (Endpoint × Polarity)} (h : rows.lookup e = some p) :
    (e,p) ∈ rows := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem stored_signs (wf : g.WellFormed nativeSignature bd)
    (edge : (e,f) ∈ g.wires) : ∃ p, AtSign nativeSignature bd g e p ∧ AtSign nativeSignature bd g f p.flip := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true] at wf
  have sign := List.all_eq_true.mp wf.2 (e,f) edge
  change (match (g.portList nativeSignature bd).lookup e, (g.portList nativeSignature bd).lookup f with
    | some p,some q => p.flip == q | _,_ => false) = true at sign
  cases left : (g.portList nativeSignature bd).lookup e <;>
    cases right : (g.portList nativeSignature bd).lookup f <;> simp [left,right] at sign
  subst_vars
  exact ⟨_,sign_mem.mp (lookup_mem left),sign_mem.mp (lookup_mem right)⟩

/-- Physical wires reverse the declared polarity, in either storage orientation. -/
theorem wire_flip (wf : g.WellFormed nativeSignature bd)
    (sign : AtSign nativeSignature bd g e p) (wire : g.HasWire e f) :
    AtSign nativeSignature bd g f p.flip := by
  rcases wire with forward | backward
  · obtain ⟨q,left,right⟩ := stored_signs wf forward
    cases sign_unique wf sign left
    exact right
  · obtain ⟨q,left,right⟩ := stored_signs wf backward
    have eq := sign_unique wf sign right
    cases p <;> cases q <;> cases eq <;> exact left

/-- All declared entries have an actual wire and hence an unambiguous mate. -/
theorem wire_exists (wf : g.WellFormed nativeSignature bd)
    (sign : AtSign nativeSignature bd g e p) : ∃ f, g.HasWire e f := by
  have declared := List.mem_map_of_mem (f := Prod.fst) (sign_mem.mpr sign)
  have ends := (ContractInventory.declared_ends wf).symm.subset declared
  obtain ⟨⟨u,v⟩,edge,loc⟩ := List.mem_flatMap.mp ends
  simp only [List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl | rfl
  · exact ⟨v,.inl edge⟩
  · exact ⟨u,.inr edge⟩

theorem mate_exists (wf : g.WellFormed nativeSignature bd)
    (sign : AtSign nativeSignature bd g e p) : ∃ f, Readback.mate g e = some f := by
  obtain ⟨f,wire⟩ := wire_exists wf sign
  exact ⟨f,ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire⟩

/-- The positive endpoint met from a negative entry is either retained or
an auxiliary of the negative fan. The excluded principal is already paired. -/
theorem entry_classification (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (negative : AtSign nativeSignature bd g e .neg) (notPrincipal : e ≠ .port j 0)
    (wire : g.HasWire e f) : f.away i j ∨ ∃ b, f = .port j (slot b) := by
  have positive := wire_flip wf negative wire
  cases f with
  | pin k => exact .inl trivial
  | port n s =>
    obtain ⟨tag,node,decl⟩ := positive
    by_cases hi : n = i
    · subst n
      have eq := (ReadbackSockets.label_of_mem (.of_wellFormed wf) node).symm.trans
        (ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1)
      cases Option.some.inj eq
      have zero : s = 0 := by
        cases s with
        | zero => rfl
        | succ s => cases s with
          | zero => contradiction
          | succ s => cases s <;> simp [nativeSignature,Tag.principal,Tag.aux,Polarity.flip] at decl
      subst s
      have eq := unique_mate (ContractWirePath.ends_unique wf) wire.symm live.2.2.2.2.2
      exact (notPrincipal eq).elim
    · by_cases hj : n = j
      · subst n
        have eq := (ReadbackSockets.label_of_mem (.of_wellFormed wf) node).symm.trans
          (ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1)
        cases Option.some.inj eq
        cases s with
        | zero => contradiction
        | succ s => cases s with
          | zero => exact .inr ⟨false,rfl⟩
          | succ s => cases s with
            | zero => exact .inr ⟨true,rfl⟩
            | succ s => simp [nativeSignature,Tag.principal,Tag.aux] at decl
      · exact .inl ⟨hi,hj⟩

/-- Positive-fan auxiliary sockets are negative reading entries. -/
theorem positive_aux_negative (live : ActiveAt nativeSignature g i j .dupPos .dupNeg) (b : Bool) :
    AtSign nativeSignature bd g (.port i (slot b)) .neg :=
  ⟨.dupPos,live.2.1,by cases b <;> rfl⟩

/-- An exterior entry precludes an inaccessible closed socket component:
its route through the two fan branches is either direct, or crosses the
other branch once and exits. No four-exterior-wire assumption is needed. -/
theorem open_route (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (negative : AtSign nativeSignature bd g e .neg) (away : e.away i j)
    (entry : g.HasWire e (.port j (slot b))) :
    (∃ f, g.HasWire (.port i (slot b)) f ∧ f.away i j ∧ e ≠ f) ∨
    (g.HasWire (.port i (slot b)) (.port j (slot (!b))) ∧
      ∃ f, g.HasWire (.port i (slot (!b))) f ∧ f.away i j ∧ e ≠ f) := by
  have notPrincipal (c : Bool) : Endpoint.port i (slot c) ≠ .port j 0 := by
    intro eq
    exact live.1 (Endpoint.port.inj eq).1
  have exteriorNe {f c} (out : g.HasWire (.port i (slot c)) f) : e ≠ f := by
    intro eq
    subst f
    have sign := wire_flip wf (positive_aux_negative live c) out
    have impossible := sign_unique wf negative sign
    cases impossible
  obtain ⟨f,out⟩ := wire_exists wf (positive_aux_negative live b)
  rcases entry_classification wf live (positive_aux_negative live b) (notPrincipal b) out with kept | ⟨c,rfl⟩
  · exact .inl ⟨f,out,kept,exteriorNe out⟩
  · have different : c ≠ b := by
      intro eq
      subst c
      have eq := unique_mate (ContractWirePath.ends_unique wf) entry.symm out.symm
      subst e
      exact away.1 rfl
    have other : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    obtain ⟨f,last⟩ := wire_exists wf (positive_aux_negative live (!b))
    rcases entry_classification wf live (positive_aux_negative live (!b)) (notPrincipal (!b)) last with kept | ⟨d,rfl⟩
    · exact .inr ⟨out,f,last,kept,exteriorNe last⟩
    · by_cases same : d = b
      · subst d
        have eq := unique_mate (ContractWirePath.ends_unique wf) entry.symm last.symm
        subst e
        exact (away.1 rfl).elim
      · have other : d = !b := by cases d <;> cases b <;> simp_all
        subst d
        have eq := unique_mate (ContractWirePath.ends_unique wf) out.symm last.symm
        have impossible := (Endpoint.port.inj eq).2
        cases b <;> simp [slot] at impossible

end S8S10.PortOrigin.NativeAnnEntryGeometry
