import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.LocalRequestChoice

/-- Decide a fan meeting from the two binder marks carried to its principal ports. -/
def choose (p n : Option Lineage.Label) : Option Bool := do
  let pos ← p.bind Lineage.Label.request
  let neg ← n.bind Lineage.Label.request
  return pos.binder == neg.binder

end S8S10.PortOrigin.LocalRequestChoice
