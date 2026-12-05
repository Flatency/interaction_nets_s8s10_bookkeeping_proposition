import S8S10.NativeKeyedNestedBeta
import S8S10.NativeKeyedBodyHeadGeometry

/-! Reprove the prior synthetic nested example via actual seam composition.
Only OLD reads, OLD corridors and OLD inner-body support are checked.
This example still has no compiler/producer reachability certificate. -/
namespace S8S10.PortOrigin.NativeKeyedNestedBeta.Regression
open NativeKeyedBodyHeadGeometry
open NativeBalancedFanRead (rawRead rawMove)
open NativeReadCorridorTransfer (Skip)

private theorem old_corridor : Skip (rawMove net key) 2
    (.port 0 2,stack false) (.port 3 0,stack true) :=
  .next (q := (.port 2 1,empty)) rfl (.next rfl .nil)

private theorem old_read : rawRead net key 12 [] (stack false) (.port 3 0) = some source := by
  decide +kernel

private theorem inner_safe : NativeKeyedBetaLeaf.ReadSafe net key 0 5 6 (stack true) (.port 0 2) := by
  decide +kernel

/-- No prior actual_post theorem or expected identity read is used here. -/
theorem derived_two : ∃ u fuel, Schedule.Steps Term.Beta 2 source u ∧ u.treeSize < source.treeSize ∧
    rawRead after.net key fuel [] empty (.pin 0) = some u := by
  have outer : net.HasWire (.port 3 0) (.port 5 2) := by
    unfold Net.HasWire
    decide +kernel
  obtain ⟨u,k,steps,smaller,read⟩ := nested_two (n := 1) (k := 6) (nextKey := key)
    well_formed active (by intro n tag node ni nj; rfl) outer (by decide)
    old_corridor outer old_read inner_safe
  have entry : rawMove after.net key (.pin 0) empty = (.follow (.port 3 0),stack false) := by rfl
  exact ⟨u,k+1,steps,smaller,by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,entry] using read⟩

end S8S10.PortOrigin.NativeKeyedNestedBeta.Regression
