import S8S10.NativeRelationalRead
import S8S10.NativeKeyedBetaScopeDemand

namespace S8S10.PortOrigin.NativeKeyedScopedAlignment
open NativeBalancedFanRead (rawRead rawMove)
open NativeRelationalRead (Alignment)
open NativeKeyedBetaScopeDemand (queried)
open NativeKeyedBetaBody (ScopedOperand)
open NativeKeyedBetaLeaf (ReadSafe)

/-- Compare the two actual old paths with the caller scope on both.
Then add the binder-prefix on the target itinerary only. This separates
alpha correspondence from the physical owner's absence in the added
prefix, without requiring either path or internal owner IDs to match. -/
theorem insert_scope [DecidableEq K] {key : Nat → Tag → K}
    (sim : Alignment (rawMove g key) (rawMove g key) R)
    (pair : R ⟨Γ,(.port j 1,old)⟩ ⟨Γ,(.port j 1,cut)⟩)
    (read : rawRead g key fuel Γ old (.port j 1) = some arg)
    (target : ∀ {f}, rawRead g key f Γ cut (.port j 1) = some arg →
      ReadSafe g key i j f cut (.port j 1) ∧
        ∀ owner ∈ queried (rawMove g key) f cut (.port j 1), owner ∉ locals) :
    ScopedOperand g key i j Γ arg locals cut := by
  obtain ⟨f,found⟩ := NativeRelationalRead.forward sim pair read
  obtain ⟨safe,avoid⟩ := target found
  exact ⟨f,safe,(NativeKeyedBetaScopeDemand.rename_read_iff found).mpr avoid⟩

end S8S10.PortOrigin.NativeKeyedScopedAlignment
