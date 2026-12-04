import S8S10.PortOriginFirst
import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.OpenFrontPorts

def input : Lineage.Input := ⟨Source.openSource,.port 0 0,Trace.openStart.net,[]⟩

def positive (i : Bool) : Lineage.Port :=
  ⟨⟨Source.originalY,[]⟩,.binder,⟨Source.outerSite i,[]⟩⟩

def negative (j : Bool) : Lineage.Port :=
  ⟨⟨Source.originalZ,[]⟩,.body,⟨Source.innerSite j,[]⟩⟩

private def check (r : RefState) (p n : Nat) : Bool :=
  [false,true].all fun i => Lineage.atPort input ⟨r⟩ p i == some (positive i) &&
    Lineage.atPort input ⟨r⟩ n i == some (negative i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certificate : First.check check 11 Trace.openStart = true := by decide +kernel

/-- Recover the four dynamic port records at the first open crossing,
    independently of the choice of rule at that crossing. -/
theorem ports (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) (i : Bool) :
    Lineage.atPort input ⟨r⟩ p i = some (positive i) ∧
    Lineage.atPort input ⟨r⟩ n i = some (negative i) := by
  have all := ((First.check_sound certificate o).at_first (First.before_of_history pre first) pair).2
  have mem : i ∈ [false,true] := by cases i <;> decide
  simpa using List.all_eq_true.mp all i mem

end S8S10.PortOrigin.OpenFrontPorts
