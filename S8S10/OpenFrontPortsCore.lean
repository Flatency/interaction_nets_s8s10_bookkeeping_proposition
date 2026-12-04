import S8S10.PortOriginFirstCore
import S8S10.PortOriginLineage

/-! Definitions and semantic elimination of a supplied first-meeting check.
This module does not import either exhaustive first-meeting certificate. -/
namespace S8S10.PortOrigin.OpenFrontPorts

def input : Lineage.Input := ⟨Source.openSource,.port 0 0,Trace.openStart.net,[]⟩

def positive (i : Bool) : Lineage.Port :=
  ⟨⟨Source.originalY,[]⟩,.binder,⟨Source.outerSite i,[]⟩⟩

def negative (j : Bool) : Lineage.Port :=
  ⟨⟨Source.originalZ,[]⟩,.body,⟨Source.innerSite j,[]⟩⟩

def check (r : RefState) (p n : Nat) : Bool :=
  [false,true].all fun i => Lineage.atPort input ⟨r⟩ p i == some (positive i) &&
    Lineage.atPort input ⟨r⟩ n i == some (negative i)

/-- Recover the four dynamic port records at the first open crossing,
    independently of the choice of rule at that crossing. -/
theorem ports_of_checked {d : Nat}
    (certificate : First.check check d Trace.openStart = true)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (pair : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) (i : Bool) :
    Lineage.atPort input ⟨r⟩ p i = some (positive i) ∧
    Lineage.atPort input ⟨r⟩ n i = some (negative i) := by
  have all := ((First.check_sound certificate o).at_first (First.before_of_history pre first) pair).2
  have mem : i ∈ [false,true] := by cases i <;> decide
  simpa using List.all_eq_true.mp all i mem


end S8S10.PortOrigin.OpenFrontPorts
