import S8S10.FrozenDiscardIdentity
import S8S10.FrozenGarbage
import S8S10.ErasureRank

namespace S8S10.PortOrigin.ErasingIdentityRank

open ErasingIdentityPrefix (I source start resultId after)
open FrozenHeadBeta (base)
open FrontCopyFanHistory (compareRequests)

private theorem keep (w : g.HasWire p q) (left : p.away i j) (right : q.away i j) :
    (contract sig g i j a b rhs).HasWire p q :=
  w.elim (fun h => Or.inl (contract_retains_wire h left right)) (fun h => Or.inr (contract_retains_wire h right left))

/-- After the four head steps the first operand principal is still facing
    the original eraser, even when the argument itself contains fans. -/
theorem entry (ct : t.Closed) : (after t).net.HasWire (.port 4 0) (.port 5 0) := by
  obtain ⟨a,node⟩ := EraserArgumentPorts.initial_root ct
  have lo : 5 < base I t := (ErasingIdentityPrefix.start t).net.lt_nextId_of_mem node
  have hi := ErasingIdentityPrefix.resultId_eq ct
  apply keep (i := resultId t+1) (j := resultId t+2) _ (by constructor <;> omega) (by constructor <;> omega)
  exact keep (i := 3) (j := base I t+1) (EraserArgumentPorts.erasing_edge ct)
    (by constructor <;> omega) (by constructor <;> omega)

/-- Every principal-to-auxiliary edge between surviving non-erasers has
    the same older parent as the original all-LAPP argument. -/
theorem ranked (ct : t.Closed) : ErasureRank.Ranked (after t).net := by
  have wf := reference_compiled_wellFormed (ErasingIdentityPrefix.closed ct)
    (ErasingIdentityPrefix.trace compareRequests ct).steps
  let reg := FanNativeWires.Regular.of_wellFormed wf
  let initialReg := FanNativeWires.Regular.of_wellFormed
    (compileRoot_wellFormed allLAPP (source t) (ErasingIdentityPrefix.closed ct))
  intro child a parent b k cx _ _ notErase _ _ wire
  have mate := ReadbackSockets.mate_of_wire reg wire
  rcases ErasingIdentityInventory.nodes cx with ⟨rfl,_⟩ | ⟨nd,lo,hi⟩
  · change Readback.mate (after t).net (.port (resultId t) 0) = some (.port parent (k+1)) at mate
    rw [ReadbackSockets.mate_of_wire reg (ErasingIdentityPrefix.root_ports ct).output.symm] at mate
    cases mate
  · by_cases eraser : child = 4
    · subst child
      exact (notErase (initialReg.tag_eq nd (EraserArgumentPorts.initial_eraser ct))).elim
    by_cases head : child = 5
    · subst child
      rw [ReadbackSockets.mate_of_wire reg (entry ct).symm] at mate
      cases mate
    obtain ⟨j,s,jlo,original⟩ := EraserArgumentPorts.initial_aux ct nd (by omega)
    have before : j < child := FrozenGarbage.compiled_ranked (source t) original
    change child < base I t at hi
    have retained := FrozenDiscardIdentity.internal_wire ct (by omega) hi jlo (by omega) original
    rw [ReadbackSockets.mate_of_wire reg retained] at mate
    exact (Endpoint.port.inj (Option.some.inj mate)).1 ▸ before

end S8S10.PortOrigin.ErasingIdentityRank
