import S8S10.CopyChainExchange
import S8S10.CopyChainWitness

namespace S8S10.PortOrigin.HistoryOracle.CopyChainPending

open CopyChainWitness (ready spread terminal pos neg)
open CopyChainExchange (Ready after)

def site (i : Bool) : Lineage.Orders.Site := ⟨(spread i).1, (spread i).2, .lam, .dupNeg⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- At the 21-step prefix, read the actual I mark and the unconsumed
    COMM offspring before either of the two LAM spreads fires. -/
theorem pending (i : Bool) : Ready ready (site i) i := by
  refine ⟨rfl, rfl, (CopyChainWitness.swap i).2.1 i, ?_, ?_⟩ <;> cases i <;> decide +kernel

theorem disjoint (i : Bool) :
    DisjointPair (site i).p (site i).n (site !i).p (site !i).n := by
  cases i <;> constructor <;> decide

/-- The two successors constructed by exchange are the two physically
    replayed schedules, including their recorded frames and allocations. -/
theorem endpoint (first : Bool) :
    after (site !first) (after (site first) ready) = terminal first := by
  cases first <;> rfl

/-- Derive the chain on both sides of the concrete swap solely from
    observations at the common prefix and disjointness of its two pairs. -/
theorem chains_from_pending (i : Bool) :
    CopyChain.Chain (terminal i) (pos i i) (neg i i) i ∧
    CopyChain.Chain (terminal !i) (pos (!i) i) (neg (!i) i) i := by
  obtain ⟨_, _, first, second⟩ :=
    CopyChainExchange.swap (pending i) (pending !i) (disjoint i)
  rw [endpoint i] at first
  have reversed := endpoint (!i)
  simp only [Bool.not_not] at reversed
  rw [reversed] at second
  cases i <;> exact ⟨first, second⟩

/-- The binder and body auxiliaries lead to the two sockets of one residual
    lambda. Its principal leads back to this branch of this call's x x. -/
theorem residual_wires (first i j : Bool) :
    let g := (terminal first).net
    let lam := (if first == i then 57 else 61) + j.toNat
    let slot := 1 + j.toNat
    g.nodes.lookup lam = some .lam ∧
    Readback.mate g (.port (pos first i) slot) = some (.port lam 1) ∧
    Readback.mate g (.port (neg first i) slot) = some (.port lam 2) ∧
    Readback.mate g (.port lam 0) = some (.port (34 + i.toNat) (RepeatedTrace.useSlot j)) := by
  cases first <;> cases i <;> cases j <;> decide +kernel

end S8S10.PortOrigin.HistoryOracle.CopyChainPending
