import S8S10.ErasureRegion
import S8S10.DemandTransparentTerminal

namespace S8S10.ErasureRank

/-- Principal-to-auxiliary links between non-erasers point to an older parent. -/
def Ranked (g : Net Tag) : Prop :=
  ∀ child a parent b k, (child,a) ∈ g.nodes → (parent,b) ∈ g.nodes →
    a ≠ .eraPos → a ≠ .eraNeg → b ≠ .eraPos → b ≠ .eraNeg →
    g.HasWire (.port child 0) (.port parent (k+1)) → parent < child

theorem contract_ranked (wf : g.WellFormed nativeSignature boundary) (ranked : Ranked g)
    (live : ActiveAt nativeSignature g i j a b) (rule : nativeRhs bit a b = some rhs)
    (erase : a = .eraPos ∨ b = .eraNeg) : Ranked (contract nativeSignature g i j a b rhs) := by
  intro child x parent y k cx py xp xn yp yn wire
  have cOld := ErasureRegion.old_node rule erase cx xp xn
  have pOld := ErasureRegion.old_node rule erase py yp yn
  exact ranked child x parent y k cOld pOld xp xn yp yn (ErasureRegion.reflect_wire wf live
    rule erase (g.lt_nextId_of_mem cOld) (g.lt_nextId_of_mem pOld) wire)

theorem preserve (wf : r.net.WellFormed nativeSignature boundary) (ranked : Ranked r.net)
    (step : RefFire o r f u) (erase : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg) :
    Ranked u.net := by
  cases step with
  | fire live rule => exact contract_ranked wf ranked live rule erase

open ContractInventory (declared_ends keys slots)
open FanNativeWires (ends end_of_wire)

private theorem port_inventory {g : Net Tag} (wf : g.WellFormed nativeSignature []) :
    (ends g.wires).Perm (g.nodes.flatMap (slots nativeSignature)) := by
  have p := declared_ends wf
  rwa [keys,List.length_nil,show ContractInventory.pins 0 = [] by rfl,List.nil_append] at p

private theorem principal_mate {g : Net Tag} (wf : g.WellFormed nativeSignature []) (resident : (n,t) ∈ g.nodes) :
    ∃ f, g.HasWire (.port n 0) f := by
  have port : Endpoint.port n 0 ∈ slots nativeSignature (n,t) :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  have hit := (port_inventory wf).mem_iff.mpr (List.mem_flatMap.mpr ⟨(n,t),resident,port⟩)
  obtain ⟨⟨a,b⟩,edge,loc⟩ := List.mem_flatMap.mp hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl | rfl
  · exact ⟨_,Or.inl edge⟩
  · exact ⟨_,Or.inr edge⟩

/-- With no boundary and no active pair, every principal must meet an actual
    auxiliary port. Its owner cannot be an eraser, whose arity is zero. -/
private theorem parent_of (wf : g.WellFormed nativeSignature [])
    (stop : NoActivePair nativeSignature g) (node : (n,t) ∈ g.nodes) :
    ∃ p b k, (p,b) ∈ g.nodes ∧ b ≠ .eraPos ∧ b ≠ .eraNeg ∧
      g.HasWire (.port n 0) (.port p (k+1)) := by
  obtain ⟨f,w⟩ := principal_mate wf node
  have other := (port_inventory wf).mem_iff.mp (end_of_wire w.symm)
  obtain ⟨⟨p,b⟩,live,slot⟩ := List.mem_flatMap.mp other
  obtain ⟨s,inside,rfl⟩ := List.mem_map.mp slot
  cases s with
  | zero => exact (DemandTransparentTerminal.passive_of_terminal wf stop n p w).elim
  | succ k =>
    have bound : k+1 < b.aux.length+1 := List.mem_range.mp inside
    exact ⟨p,b,k,live,by rintro rfl; simp [Tag.aux] at bound,
      by rintro rfl; simp [Tag.aux] at bound,w⟩

/-- In a boundary-free terminal net a non-eraser would have an infinite
    descent of non-eraser parents. Erasers also need a parent, so the whole
    physical net, including its wiring, is empty. -/
theorem terminal_empty (wf : g.WellFormed nativeSignature []) (ranked : Ranked g)
    (stop : NoActivePair nativeSignature g) : g.nodes = [] ∧ g.wires = [] := by
  have absent (n : Nat) : ∀ t, (n,t) ∈ g.nodes → t ≠ .eraPos → t ≠ .eraNeg → False := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t live pos neg
      obtain ⟨p,b,k,parent,bp,bn,w⟩ := parent_of wf stop live
      exact ih p (ranked n t p b k live parent pos neg bp bn w) b parent bp bn
  have empty : g.nodes = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨n,t⟩ live
    obtain ⟨p,b,_,parent,bp,bn,_⟩ := parent_of wf stop live
    exact absent p b parent bp bn
  refine ⟨empty, List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  rintro ⟨e,f⟩ wire
  have hit := (port_inventory wf).mem_iff.mp (end_of_wire (Or.inl wire : g.HasWire e f))
  simp [empty] at hit

end S8S10.ErasureRank
