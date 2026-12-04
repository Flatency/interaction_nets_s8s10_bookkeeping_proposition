import S8S10.ContractWirePath

namespace S8S10.IdentityBetaContext

open ContractWire ContractWire.Connectivity ContractWirePath
open FanNativeWires (end_of_wire slot_of_wire)

/-- The native β patch joins the binder to the argument, and the body to
    the result socket. It allocates no cells. -/
def patch : Net Tag := ⟨[],[(.pin 0,.pin 2),(.pin 1,.pin 3)]⟩

theorem native_patch (bit : Bool) : nativeRhs bit .lam .app = some patch := by
  cases bit <;> rfl

abbrev after (g : Net Tag) (i j : Nat) := contract nativeSignature g i j .lam .app patch

private theorem typed : ValidRHS nativeSignature .lam .app patch :=
  nativeRhs_valid _ _ false _ (native_patch false)

private theorem old_outer (h : e.away i j) : oldEnd i j 2 e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port n k => obtain ⟨hi,hj⟩ := h; simp [oldEnd,hi,hj]

private theorem frameWalk (w : g.HasWire x y) (hx : oldEnd i j 2 x = some u)
    (hy : oldEnd i j 2 y = some v) :
    Walk (staged nativeSignature g i j .lam patch) u v := by
  have insert {s t z z'} (mem : (s,t) ∈ g.wires)
      (hs : oldEnd i j 2 s = some z) (ht : oldEnd i j 2 t = some z') :
      Walk (staged nativeSignature g i j .lam patch) z z' :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s,t),mem,by
      change both (oldEnd i j 2) (s,t) = some (z,z')
      simp [both,hs,ht]⟩))
  exact w.elim (fun m => insert m hx hy) (fun m => (insert m hy hx).symm)

/-- In an arbitrary surrounding net, the argument's old neighbour and the
    result's old neighbour become each other's mates after identity β. -/
theorem splice (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (identity : g.HasWire (.port i 1) (.port i 2))
    (argument : g.HasWire (.port j 1) arg) (result : g.HasWire (.port j 2) out)
    (ha : arg.away i j) (ho : out.away i j) : (after g i j).HasWire arg out := by
  have ne : arg ≠ out := by
    rintro rfl
    cases unique_mate (ends_unique wf) argument.symm result.symm
  have ji := Ne.symm live.1
  have left := frameWalk argument.symm (old_outer ha)
    (v := .socket 2) (by simp [oldEnd,ji])
  have middle := frameWalk (i := i) (j := j) identity (u := .socket 0) (v := .socket 1)
    (by simp [oldEnd]) (by simp [oldEnd])
  have right := frameWalk result (u := .socket 3) (by simp [oldEnd,ji]) (old_outer ho)
  let ws := staged nativeSignature g i j .lam patch
  have first : Walk ws (.socket 0) (.socket 2) := .edge (List.mem_append_right _ (.head _))
  have second : Walk ws (.socket 1) (.socket 3) := .edge (List.mem_append_right _ (.tail _ (.head _)))
  exact (hasWire_iff wf live typed _ _).mpr
    ⟨ne,left.trans (first.symm.trans (middle.trans (second.trans right)))⟩

private theorem retain (w : g.HasWire e f) (he : e.away i j) (hf : f.away i j) :
    (after g i j).HasWire e f :=
  w.elim (fun m => .inl (contract_retains_wire m he hf)) (fun m => .inr (contract_retains_wire m hf he))

private theorem oldMate (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j .lam .app) (w : (after g i j).HasWire e f) :
    e.away i j ∧ ∃ other, g.HasWire e other := by
  have m := (ContractInventory.declared_ends (contract_wellFormed wf live typed)).mem_iff.mp (end_of_wire w)
  rw [ContractInventory.keys_contract] at m
  change e ∈ (ContractInventory.pins boundary.length ++
    (ContractInventory.residents i j g).flatMap (ContractInventory.slots nativeSignature)) ++ [] at m
  simp only [List.append_nil,List.mem_append] at m
  have declared : e.away i j ∧ e ∈ (g.portList nativeSignature boundary).map Prod.fst := by
    rw [ContractInventory.keys]
    rcases m with pin | obj
    · refine ⟨?_, List.mem_append_left _ pin⟩
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp pin
      trivial
    · obtain ⟨⟨n,t⟩,kept,slot⟩ := List.mem_flatMap.mp obj
      obtain ⟨old,clear⟩ := List.mem_filter.mp kept
      refine ⟨?_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨(n,t),old,slot⟩)⟩
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp slot
      simpa [Endpoint.away] using clear
  have endMem := (ContractInventory.declared_ends wf).mem_iff.mpr declared.2
  obtain ⟨⟨u,v⟩,edge,hit⟩ := List.mem_flatMap.mp endMem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact ⟨declared.1,v,.inl edge⟩
  · exact ⟨declared.1,u,.inr edge⟩

private theorem neighbourAway (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (identity : g.HasWire (.port i 1) (.port i 2))
    (argument : g.HasWire (.port j 1) arg) (result : g.HasWire (.port j 2) out)
    (he : e.away i j) (na : e ≠ arg) (no : e ≠ out) (wire : g.HasWire e v) : v.away i j := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have clash {v k} (h : e = .port v k) : v ≠ i ∧ v ≠ j := by
    subst e
    exact he
  cases v with
  | pin => trivial
  | port n k =>
    constructor
    · rintro rfl
      have bound : k ≤ 2 := slot_of_wire reg live.2.1 wire.symm
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact (clash (unique_mate reg.unique wire.symm live.2.2.2.2.2)).2 rfl
      · exact (clash (unique_mate reg.unique wire.symm identity)).1 rfl
      · exact (clash (unique_mate reg.unique wire.symm identity.symm)).1 rfl
    · rintro rfl
      have bound : k ≤ 2 := slot_of_wire reg live.2.2.1 wire.symm
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact (clash (unique_mate reg.unique wire.symm live.2.2.2.2.2.symm)).1 rfl
      · exact na (unique_mate reg.unique wire.symm argument)
      · exact no (unique_mate reg.unique wire.symm result)

/-- Exact wire relation on all endpoints. The contractum contains the one
    splice in either orientation and every old wire disjoint from the pair. -/
theorem wire_iff (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (identity : g.HasWire (.port i 1) (.port i 2))
    (argument : g.HasWire (.port j 1) arg) (result : g.HasWire (.port j 2) out)
    (ha : arg.away i j) (ho : out.away i j) (e f : Endpoint) :
    (after g i j).HasWire e f ↔
      (e.away i j ∧ f.away i j ∧ g.HasWire e f) ∨
      (e = arg ∧ f = out) ∨ (e = out ∧ f = arg) := by
  have joined := splice wf live identity argument result ha ho
  have unique := ends_unique (contract_wellFormed wf live typed)
  constructor
  · intro wire
    by_cases ea : e = arg
    · subst e; exact .inr (.inl ⟨rfl,unique_mate unique wire joined⟩)
    by_cases eo : e = out
    · subst e; exact .inr (.inr ⟨rfl,unique_mate unique wire joined.symm⟩)
    obtain ⟨exterior,v,old⟩ := oldMate wf live wire
    have away := neighbourAway wf live identity argument result exterior ea eo old
    obtain rfl := unique_mate unique wire (retain old exterior away)
    exact .inl ⟨exterior,away,old⟩
  · rintro (⟨he,hf,old⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact retain old he hf
    · exact joined
    · exact joined.symm

end S8S10.IdentityBetaContext
