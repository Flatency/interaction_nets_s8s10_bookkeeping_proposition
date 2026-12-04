import S8S10.IdentityErasure
import S8S10.ErasureRank

namespace S8S10.PortOrigin.IdentityErasure

open ErasureRank (Ranked)
open FanNativeWires (ends)
open ContractInventory (slots declared_ends)

/-- In a one-pin net an external principal in a terminal state must have
    an external, non-eraser parent. All three sockets of the root LAM
    already have mates, including its two mutually connected auxiliaries. -/
private theorem parent_outside (wf : g.WellFormed nativeSignature [.neg]) (root : AtRoot g n)
    (stop : NoActivePair nativeSignature g) (mem : (c,t) ∈ g.nodes) (off : c ≠ n) :
    ∃ p b k, (p,b) ∈ g.nodes ∧ p ≠ n ∧ b ≠ .eraPos ∧ b ≠ .eraNeg ∧
      g.HasWire (.port c 0) (.port p (k+1)) := by
 
  have here : Endpoint.port c 0 ∈ ends g.wires := by
    apply (declared_ends wf).mem_iff.mpr
    rw [ContractInventory.keys]
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩
  obtain ⟨⟨a,b⟩,w,loc⟩ := List.mem_flatMap.mp here
  have mate : ∃ z, g.HasWire (.port c 0) z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at loc
    rcases loc with rfl | rfl
    · exact ⟨_,.inl w⟩
    · exact ⟨_,.inr w⟩
  obtain ⟨z,wire⟩ := mate
  have other := (declared_ends wf).mem_iff.mp (FanNativeWires.end_of_wire wire.symm)
  rw [ContractInventory.keys] at other
  rcases List.mem_append.mp other with pin | port
  · change z ∈ [Endpoint.pin 0] at pin
    obtain rfl := List.mem_singleton.mp pin
    cases unique_mate (ContractWirePath.ends_unique wf) wire.symm root.output
    exact (off rfl).elim
  · obtain ⟨⟨p,b⟩,resident,aux⟩ := List.mem_flatMap.mp port
    obtain ⟨s,bound,rfl⟩ := List.mem_map.mp aux
    cases s with
    | zero => exact (DemandTransparentTerminal.passive_of_terminal wf stop c p wire).elim
    | succ k =>
      have arity : k+1 < b.aux.length+1 := List.mem_range.mp bound
      have external : p ≠ n := by
        rintro rfl
        let reg := FanNativeWires.Regular.of_wellFormed wf
        have eq := (ReadbackSockets.label_of_mem reg resident).symm.trans (ReadbackSockets.label_of_mem reg root.lam)
        obtain rfl := Option.some.inj eq
        change k+1 < 3 at arity
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · cases unique_mate (ContractWirePath.ends_unique wf) wire.symm root.body.symm
        · cases unique_mate (ContractWirePath.ends_unique wf) wire.symm root.body
      exact ⟨p,b,k,resident,external,by rintro rfl; simp [Tag.aux] at arity,
        by rintro rfl; simp [Tag.aux] at arity,wire⟩

theorem terminal_shape (wf : g.WellFormed nativeSignature [.neg]) (root : AtRoot g n)
    (ranked : Ranked g) (stop : NoActivePair nativeSignature g) :
    g.nodes = [(n,.lam)] ∧ g.wires.length = 2 := by
  have absent (c : Nat) : ∀ t, (c,t) ∈ g.nodes → c ≠ n → t ≠ .eraPos → t ≠ .eraNeg → False := by
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro t resident outside pos neg
      obtain ⟨p,b,k,parent,pn,bp,bn,wire⟩ := parent_outside wf root stop resident outside
      exact ih p (ranked c t p b k resident parent pos neg bp bn wire) b parent pn bp bn
  have unique (c t) (resident : (c,t) ∈ g.nodes) : c = n := by
    apply Classical.byContradiction
    intro h
    obtain ⟨p,b,_,parent,pn,bp,bn,_⟩ := parent_outside wf root stop resident h
    exact absent p b parent pn bp bn
  have shape : g.nodes = [(n,.lam)] := by
    have nodup := ReachableNodeIds.of_wellFormed wf
    have mem := root.lam
    cases eq : g.nodes with
    | nil => simp [eq] at mem
    | cons h rest =>
      obtain ⟨c,t⟩ := h
      have there : (c,t) ∈ g.nodes := eq ▸ List.mem_cons_self
      obtain rfl := unique _ _ there
      let reg := FanNativeWires.Regular.of_wellFormed wf
      have tags := (ReadbackSockets.label_of_mem reg there).symm.trans (ReadbackSockets.label_of_mem reg mem)
      obtain rfl := Option.some.inj tags
      have empty : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        rintro ⟨c',t'⟩ hr
        have outside := (List.nodup_cons.mp (by simpa only [eq,List.map_cons] using nodup)).1
        have same := unique c' t' (eq ▸ (List.mem_cons_of_mem _ hr))
        exact outside (same ▸ List.mem_map_of_mem (f := Prod.fst) hr)
      rw [empty]
  have count := (declared_ends wf).length_eq
  simp [shape,FanNativeWires.ends,ContractInventory.keys,slots,ContractInventory.pins,nativeSignature,Tag.aux,
    List.length_flatMap,List.map_const'] at count
  exact ⟨shape,by omega⟩

/-- Count every erasing interaction through a genuine whole-net halt. -/
theorem terminal_cost (wf : r.net.WellFormed nativeSignature [.neg]) (only : ErasureRegion.OnlyErasing r.net)
    (root : AtRoot r.net n) (ranked : Ranked r.net) (tr : Schedule.Trace (RefFire o) fs r u)
    (halt : Schedule.Terminal (RefStep o) u) :
    u.net.nodes = [(n,.lam)] ∧ u.net.wires.length = 2 ∧ fs.length + 2 = r.net.wires.length := by
  have rank : Ranked u.net := by
    induction tr with
    | nil => exact ranked
    | cons step _ ih =>
      exact ih (step.wellFormed wf) (ErasureRegion.preserve wf only step) (root.preserve wf step)
        (ErasureRank.preserve wf ranked step (by cases step with | fire pair _ => exact only _ _ _ _ pair)) halt
  obtain ⟨kept,_,_,_,balance⟩ := finite root wf only tr
  obtain ⟨nodes,wires⟩ := terminal_shape (reference_wellFormed tr.steps wf) kept rank ((ref_terminal_iff o u).mp halt)
  exact ⟨nodes,wires,by omega⟩

end S8S10.PortOrigin.IdentityErasure
