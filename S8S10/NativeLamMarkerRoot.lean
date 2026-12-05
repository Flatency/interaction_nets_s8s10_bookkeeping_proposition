import S8S10.NativeLamMarkerProducedRead

/-! Assemble the actual finite old root tree from its two marked copied-binder
leaves, then invoke the generic dynamic-frame boundary transfer theorem. -/
namespace S8S10.PortOrigin.NativeLamMarkerRoot

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness
open NativeLamMarkerApplication (frames)
open NativeLamDynamicCheck (Check)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open FanContext (Context)

/-- The finite old tree has exactly two copied-binder leaves. All four
other variable leaves query retained owners. Each copied leaf is supplied
by its producer-derived physical marked-path theorem, not an assumed Check. -/
theorem root_checked (ctx : Context Key) : Check s5 f5 13 [] (.pin 0,ctx) := by
  have left := NativeLamMarkerProducedRead.leaf_checked false ctx
  have right := NativeLamMarkerProducedRead.leaf_checked true ctx
  change (True ∧ (True ∧ Check s5 f5 1 (frames false) (binderPoint false ctx).cursor)) ∧
    (True ∧ (True ∧ Check s5 f5 1 (frames true) (binderPoint true ctx).cursor))
  exact ⟨⟨trivial,⟨trivial,left⟩⟩,⟨trivial,⟨trivial,right⟩⟩⟩

/-- Complete post-copy root readability follows from the actual old read,
the two marked leaves assembled above, and the actual LAM firing. The new
root result is a conclusion of boundary_forward, not an execution premise. -/
theorem root_transferred (ctx : Context Key) :
    ∃ fuel, rawRead s6.net (labelKey s6) fuel [] ctx (.pin 0) =
      some (.app operand operand) :=
  NativeLamDynamicRead.boundary_forward closed pre5 fire5 copy_action
    (root_read ctx) (root_checked ctx)

end S8S10.PortOrigin.NativeLamMarkerRoot
