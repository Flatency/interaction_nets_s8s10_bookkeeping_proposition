import S8S10.NativeKeyedPrefixDemand
import S8S10.NativeAnnLastRetained

namespace S8S10.PortOrigin.NativeKeyedPrefixDemand.Regression

open NativeAnnLastWitness (s4 target)
open NativeAnnLastRetained (originKey)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawRead)
open LampingReadbackConstruction (ForkKey)

def empty : FanContext.Context (Option ForkKey) := fun _ => []
def extra : FanContext.Context (Option ForkKey) := fun name => if name = some originKey then [true] else []

/-- The compiled copied window actually pops this key, but its path already
pushes the branch bit: no incoming bit of that key is needed. -/
theorem observed_but_unused :
    some originKey ∈ NativeKeyedObservedKeys.observed s4.net (labelKey s4) 40 empty (.pin 0) ∧
    demand s4.net (labelKey s4) 40 empty (.pin 0) (some originKey) = 0 ∧
    empty (some originKey) ≠ extra (some originKey) := by decide +kernel

/-- Whole-stack equality at observed keys is unavailable, yet the old
successful read replays with the additional incoming tail bit. -/
theorem replay : rawRead s4.net (labelKey s4) 40 [] extra (.pin 0) = some target := by
  have req : Agree (demand s4.net (labelKey s4) 40 empty (.pin 0)) empty extra := by
    intro key
    by_cases h : key = some originKey
    · subst key
      simp only [observed_but_unused.2.1,List.take_zero]
    · simp only [empty,extra,if_neg h]
  exact NativeKeyedBetaBody.compatible_read (compatible req) (NativeAnnLastRetained.checkpoints .rightBeta)

end S8S10.PortOrigin.NativeKeyedPrefixDemand.Regression
