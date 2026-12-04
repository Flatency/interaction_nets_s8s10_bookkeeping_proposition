import S8S10.PortOriginFirst
import S8S10.OpenFrontPortsPartD

/-! Keep the original checked first-crossing theorem available at this import.
Definitions and the conditional semantic theorem live in `OpenFrontPortsCore`.
The exhaustive proof is split into bounded kernel checks with exact move-list
coverage. Reproduce its source with `OpenFrontPortsGenerate.lean --check` or
`--write`; generation itself is not proof validation. -/
namespace S8S10.PortOrigin.OpenFrontPorts

private theorem certificate : First.check check 11 Trace.openStart = true :=
  Certificate.certificate_

/-- Recover the four dynamic port records at the first open crossing,
    independently of the choice of rule at that crossing. -/
theorem ports (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) (i : Bool) :
    Lineage.atPort input ⟨r⟩ p i = some (positive i) ∧
    Lineage.atPort input ⟨r⟩ n i = some (negative i) :=
  ports_of_checked certificate pre first pair i

end S8S10.PortOrigin.OpenFrontPorts
