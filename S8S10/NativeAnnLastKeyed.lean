import S8S10.NativeAnnLastWitness
import S8S10.NativeAnnSplice

/-! In this single fixed-ANN fixture there is one logical branch stack.
The explicit Unit key is not a public producer-key reconstruction or a
criterion for choosing ANN. -/
namespace S8S10.PortOrigin.NativeAnnLastKeyed

open NativeAnnLastWitness
open NativeBalancedFanRead (rawRead)

private def fixtureKey (_ : Nat) (_ : Tag) : Unit := ()

def read (r : RefState) (fuel : Nat) :=
  rawRead r.net fixtureKey fuel [] (fun _ => []) (.pin 0)

/-- The same executable keyed reader observes the correct term throughout
the three checkpoints where the plain reader fails at *every* fuel. -/
theorem reads : read s0 30 = some source ∧ read s1 30 = some afterFirstSource ∧
    read s2 30 = some afterFirstSource ∧ read s3 30 = some afterLeftSource ∧
    read s4 30 = some target ∧ read s5 30 = some target := by
  decide +kernel

/-- The fixed physical execution has three source β edges and two
semantically silent edges. The real network trace and the universal
plain-reader failure are separately proved in `NativeAnnLastWitness`. -/
theorem projects : Schedule.Steps Term.Beta 3 source target ∧
    read s2 30 = some afterFirstSource ∧ read s3 30 = some afterLeftSource ∧
    read s4 30 = some target ∧ read s5 30 = some target :=
  ⟨source_steps,reads.2.2⟩

end S8S10.PortOrigin.NativeAnnLastKeyed
