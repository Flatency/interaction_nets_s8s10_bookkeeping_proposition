import S8S10.FanExchangeGraph
import S8S10.FanNativeWires
import S8S10.FanModelRegular

namespace S8S10.FanNativeWires

/-- The physical native rewrite preserves the socket and node invariants at
    each step, so the correspondence can be iterated through a finite trace. -/
theorem regular_after (reg : Regular g) (active : ActiveAt nativeSignature g p n a .dupNeg)
    (kind : a = .dupPos ∨ a = .lam) (selected : nativeRhs false a .dupNeg = some rhs) :
    Regular (contract nativeSignature g p n a .dupNeg rhs) :=
  reg_after reg active kind selected (model_end_perm reg active kind selected)

end S8S10.FanNativeWires

namespace S8S10.FanExchangeGraph

open FanNativeWires

/-- Exact agreement of both allocated graphs after commuting two disjoint
    native spreads, even when their auxiliary ports were wired to each other. -/
theorem square (reg : Regular g)
    (hx : ActiveAt nativeSignature g xp xn a .dupNeg)
    (hy : ActiveAt nativeSignature g yp yn b .dupNeg)
    (apart : DisjointPair xp xn yp yn)
    (kx : a = .dupPos ∨ a = .lam) (ky : b = .dupPos ∨ b = .lam)
    (sx : nativeRhs false a .dupNeg = some rx) (sy : nativeRhs false b .dupNeg = some ry) :
    Correspond g.nextId (fire (fire g xp xn a rx) yp yn b ry) (fire (fire g yp yn b ry) xp xn a rx) := by
  have back : DisjointPair yp yn xp xn :=
    ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
  exact join_models reg hx hy apart (four_of_native kx sx) (four_of_native ky sy)
    (wire_iff reg hx kx sx) (wire_iff reg hy ky sy)
    (wire_iff (regular_after reg hx kx sx) (hy.after_disjoint apart) ky sy)
    (wire_iff (regular_after reg hy ky sy) (hx.after_disjoint back) kx sx)

/-- Transport the actual successor at the renamed active pair. All allocations
    in this suffix take the same address in the two executions. -/
theorem advance (rel : Correspond base g h) (rg : Regular g) (rh : Regular h)
    (hx : ActiveAt nativeSignature g p n a .dupNeg)
    (kx : a = .dupPos ∨ a = .lam) (sx : nativeRhs false a .dupNeg = some rhs) :
    Correspond base (fire g p n a rhs) (fire h (swap base p) (swap base n) a rhs) :=
  advance_models rel (four_of_native kx sx) (wire_iff rg hx kx sx)
    (wire_iff rh (rel.active hx) kx sx)

end S8S10.FanExchangeGraph
