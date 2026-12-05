import S8S10.NativeKeyedNfrcAlignment
import S8S10.NativeKeyedCopySyntaxAlignmentRegression
import S8S10.NativeKeyedNfrcRegression
import S8S10.NativeKeyedPrefixDemand

namespace S8S10.PortOrigin.NativeKeyedLaterAlignmentRegression
open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedOwnerTransport (Aligned)
open NativeKeyedExteriorAlignment
open NativeKeyedExteriorRead (Uninspected)

namespace Paired
open NativeKeyedPairedFrames (r2 r3 beta beta_fire mv key env branch argFuel)
open NativeKeyedCopySyntaxAlignment (exchange exchange_injective)

/-- Restrict the installer-derived operand relation to its INTERNAL λ
body. Its physical owner 14 stays fixed; the copied z owner still changes. -/
theorem old_alignment (b : Bool) : Aligned mv mv (exchange 18 b) (22+b.toNat)
    (branch false) (branch b) (.port 14 2) (.port 14 2) := by
  have old := NativeKeyedCopySyntaxAlignment.Regression.all_aligned b (23+b.toNat)
    (ctx := branch false) (other := branch b) (by rfl) (by cases b <;> rfl)
  cases b <;> exact old.2

theorem old_read (b : Bool) : rawRead r2.net key (22+b.toNat) (14::env false)
    (branch false) (.port 14 2) = some (.app (.var 2) (.app (.var 0) (.var 1))) := by
  cases b <;> decide +kernel

/-- Only old node exclusion is checked. The later beta consumes 9 and 8,
while this internal body queries h=1, q=14, and the paired copied z. -/
theorem old_exterior (b c : Bool) : Uninspected r2.net key 9 8 (22+b.toNat)
    (branch c) (.port 14 2) := by
  apply uninspected_of_safe
  cases b <;> cases c <;> decide +kernel

/-- A real later beta in the mixed compiled history preserves the paired
owner relation below the operand's internal lambda. No post-read check. -/
theorem after_beta_aligned (b : Bool) :
    Aligned (rawMove r3.net (NativeRetainedFanNames.labelKey r3))
      (rawMove r3.net (NativeRetainedFanNames.labelKey r3)) (exchange 18 b) (22+b.toNat)
      (branch false) (branch b) (.port 14 2) (.port 14 2) :=
  fire_aligned NativeKeyedPairedFrames.wf beta_fire (exchange_injective 18 b)
    (old_alignment b) (old_exterior b false) (old_exterior b b) (by decide) (by decide) (old_read b)

theorem after_beta_support (b : Bool) :
    NativeKeyedBetaScopeDemand.queried (rawMove r3.net (NativeRetainedFanNames.labelKey r3))
      (22+b.toNat) (branch b) (.port 14 2) = [1,14,18+b.toNat] := by
  have old := NativeKeyedOwnerTransport.read_transfer (exchange_injective 18 b) (old_alignment b) (old_read b)
  rw [(support_eq (fire_preserved NativeKeyedPairedFrames.wf beta_fire (old_exterior b b) (by decide) old)).2]
  have queries := NativeKeyedCopySyntaxAlignment.Regression.owners_at_success b
    (NativeKeyedCopySyntaxAlignment.Regression.paired_read b)
  cases b <;> exact queries
end Paired

namespace ChangedCorridor
open NativeKeyedNfrc.Regression (c5 c6 a5 fire5 wf)
abbrev key := NativeRetainedFanNames.labelKey c5
abbrev mv := rawMove c5.net key
def body : Term := .app (.app (.var 2) (.app (.lam (.var 0)) (.var 1)))
  (.app (.lam (.var 0)) (.var 0))

theorem actual_entry : c5.net.HasWire (.port 22 2) (.port 24 1) := by
  unfold Net.HasWire; decide +kernel

theorem entry_valid : NativeAnnRetainedLayer.Survivor c5.net [.neg] 30 24 (.port 22 2) :=
  ⟨by decide,⟨.lam,by decide +kernel,rfl⟩⟩

/-- This is an actual descendant of the successful keyed root, inside
three lexical frames. The old graph is ordinary-unreadable at its root. -/
theorem root_path : NativeKeyedBodyHeads.Descends mv [] (fun _ => []) (.pin 0)
    [22,19,16] (fun _ => []) (.port 22 2) :=
  .lam rfl (.lam rfl (.lam rfl .here))

theorem old_read : rawRead c5.net key 40 [22,19,16] (fun _ => []) (.port 30 1) = some body := by
  decide +kernel

theorem old_exterior : Uninspected c5.net key 30 24 40 (fun _ => []) (.port 30 1) := by
  apply uninspected_of_safe
  decide +kernel

theorem old_entry_read : rawRead c5.net key 42 [22,19,16] (fun _ => []) (.port 22 2) = some body := by
  exact ((NativeKeyedNfrc.skip_two key wf
    (show ActiveAt nativeSignature c5.net 30 24 .nfrcPos .nfrcNeg by
      unfold ActiveAt Net.HasWire; decide +kernel) actual_entry (fun _ => [])).add 40 [22,19,16]).trans old_read

/-- Old input stacks may be ARBITRARY: balanced pushes protect the copied
binders in this real finite subtree. No post-tree is calculated. -/
theorem after_cancel_aligned (other : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    Aligned (rawMove c6.net (NativeRetainedFanNames.labelKey c6))
      (rawMove c6.net (NativeRetainedFanNames.labelKey c6)) id 40
      (fun _ => []) other (.port 22 2) (.port 22 2) := by
  apply NativeKeyedNfrcAlignment.cancel_aligned wf fire5 rfl entry_valid actual_entry
    (fun _ _ eq => eq)
    (NativeKeyedOwnerTransport.of_compatible
      (NativeKeyedPrefixDemand.compatible_of_empty_read old_entry_read other)) old_exterior
  · exact uninspected_transfer (NativeKeyedPrefixDemand.compatible_of_empty_read old_read other) old_exterior
  · exact old_read

/-- The changed entry now skips both consumed NFRC nodes. The complete
remaining cursor support (including stacks and internal copied owners) is
transported by the installer theorem, not inferred from equal term values. -/
theorem after_cancel_preserved : Preserved c5.net key c6.net (NativeRetainedFanNames.labelKey c6)
    40 (fun _ => []) (.port 30 1) (.port 22 2) :=
  NativeKeyedNfrcAlignment.cancel_preserved wf fire5 rfl entry_valid actual_entry old_exterior old_read

theorem after_cancel_support :
    NativeKeyedObservedKeys.observed c6.net (NativeRetainedFanNames.labelKey c6) 40
      (fun _ => []) (.port 22 2) = NativeKeyedObservedKeys.observed c5.net key 40 (fun _ => []) (.port 30 1) ∧
    NativeKeyedBetaScopeDemand.queried (rawMove c6.net (NativeRetainedFanNames.labelKey c6))
      40 (fun _ => []) (.port 22 2) = NativeKeyedBetaScopeDemand.queried mv 40 (fun _ => []) (.port 30 1) :=
  support_eq after_cancel_preserved

/-- Explicit evidence that this is NOT the exterior-entry case: the
old entry's head is consumed, and the two new/old moves really differ. -/
theorem entry_changed : Readback.mate c5.net (.port 22 2) = some (.port 24 1) ∧
    Readback.mate c6.net (.port 22 2) = some (.port 28 2) ∧
    mv (.port 22 2) (fun _ => []) ≠ rawMove c6.net (NativeRetainedFanNames.labelKey c6) (.port 22 2) (fun _ => []) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro eq
  have heads := congrArg Prod.fst eq
  have different : (mv (.port 22 2) (fun _ => [])).1 ≠
      (rawMove c6.net (NativeRetainedFanNames.labelKey c6) (.port 22 2) (fun _ => [])).1 := by decide +kernel
  exact different heads
end ChangedCorridor

end S8S10.PortOrigin.NativeKeyedLaterAlignmentRegression
