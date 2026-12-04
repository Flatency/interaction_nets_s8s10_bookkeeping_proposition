import S8S10.DemandPhasePatch

namespace S8S10.DemandPhase

/-- A proof-side demand annotation. Wires preserve the phase; the root pin
    is hot, and ports of each resident node follow its local phase rule. -/
structure Coloring (g : Net Tag) where
  nodePhase : Nat → Bool
  color : Endpoint → Bool
  pin : color (.pin 0) = true
  ports : ∀ i t, (i,t) ∈ g.nodes → ∀ k, color (.port i k) = portPhase t (nodePhase i) k
  allowed : ∀ i t, (i,t) ∈ g.nodes → Allowed t (nodePhase i)
  wires : ∀ e f, (e,f) ∈ g.wires → color e = color f

abbrev Colored (g : Net Tag) := Nonempty (Coloring g)

end S8S10.DemandPhase
