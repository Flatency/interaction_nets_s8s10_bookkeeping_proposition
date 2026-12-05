import S8S10.NativeKeyedCopySyntaxAlignment
import S8S10.NativeKeyedSuccessfulSupport
import S8S10.NativeKeyedPairedFramesBeta

namespace S8S10.PortOrigin.NativeKeyedCopySyntaxAlignment.Regression
open NativeKeyedPairedFrames (copy copy_fire r2 r3 beta beta_fire key mv env branch originKey argFuel)
open NativeOrdinaryArgumentReady.Regression (source closed r0 r1 f0 fire0 afterOuter operand)
open NativeBalancedFanRead (rawRead)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedOwnerTransport
open NativeKeyedUseSurvival (Core)

/-- The source-original operand certificate is checked before either
firing. Its transport over the outer beta is the existing normal-prefix
theorem, rather than a checked post-copy read comparison. -/
theorem initial_operand : Compiler.SyntaxAt r0.net [7,1] (.port 8 1) operand := by
  apply Compiler.SyntaxAt.lam (id := 14) (by decide +kernel) (by unfold Net.HasWire; decide +kernel)
  apply Compiler.SyntaxAt.app (id := 15) (by decide +kernel) (by unfold Net.HasWire; decide +kernel)
  · exact .var (by decide) rfl (by decide +kernel)
      (.via (id := 17) (by unfold Net.HasWire; decide +kernel) (.inr rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))
  · apply Compiler.SyntaxAt.app (id := 16) (by decide +kernel) (by unfold Net.HasWire; decide +kernel)
    · exact .var (by decide) rfl (by decide +kernel) (.direct (by unfold Net.HasWire; decide +kernel))
    · exact .var (by decide) rfl (by decide +kernel) (.direct (by unfold Net.HasWire; decide +kernel))

/-- Every fuel and arbitrary incoming stacks with the paired top bits.
The actual compiler history supplies the post-copy negative-key exclusion. -/
theorem all_aligned (b : Bool) (fuel : Nat)
    (left : ctx (some originKey) = false :: xs)
    (right : other (some originKey) = b :: ys) :
    Aligned mv mv (exchange 18 b) fuel ctx other (.port 8 1) (.port 8 1) := by
  apply compiled_normal_alignment closed
    (show Schedule.Trace (RefFire NativeAnnLastWitness.oracle) [f0] r0 r1 from .cons fire0 .nil)
    initial_operand (by decide)
    (by intro f mem; obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl,by decide,by decide⟩)
    copy_fire ⟨rfl,rfl⟩ (by decide +kernel) (by decide) left right fuel

theorem paired_read (b : Bool) : rawRead r2.net key (argFuel b) (env b)
    (branch b) (.port 8 1) = some operand := by
  have aligned := all_aligned b (argFuel b)
    (ctx := branch false) (other := branch b) (by rfl) (by cases b <;> rfl)
  have frames : (env false).map (exchange 18 b) = env b := by cases b <;> rfl
  simpa only [frames] using read_transfer (exchange_injective 18 b) aligned
    (NativeKeyedPairedFrames.base_read b)

/-- Exact ordered owner support at ANY successful fuel/environment. The
internal q query remains owner 14, while z follows its copied frame. -/
theorem owners_at_success (b : Bool)
    (hit : rawRead r2.net key fuel Γ (branch b) (.port 8 1) = some t) :
    NativeKeyedBetaScopeDemand.queried mv fuel (branch b) (.port 8 1) = [1,14,18+b.toNat] := by
  rw [(NativeKeyedSuccessfulSupport.stable hit (paired_read b)).2]
  rw [queries_map (all_aligned b (argFuel b)
    (ctx := branch false) (other := branch b) (by rfl) (by cases b <;> rfl)),
    NativeKeyedPairedFrames.base_queries b]
  cases b <;> rfl

/-- The positive-key support also stabilizes at every successful fuel;
no empty-stack success is assumed (it is impossible in this history). -/
theorem keys_at_success (b : Bool)
    (hit : rawRead r2.net key fuel Γ (branch b) (.port 8 1) = some t) :
    NativeKeyedObservedKeys.observed r2.net key fuel (branch b) (.port 8 1) = [some originKey] :=
  (NativeKeyedSuccessfulSupport.stable hit (paired_read b)).1.trans (NativeKeyedPairedFrames.observed b)

/-- Arbitrary-fuel compatibility at every actual body descendant follows
from stable operand support and the real producer APP-front barrier. -/
theorem compatible_at_success (b : Bool)
    (hit : rawRead r2.net key fuel Γ (branch b) (.port 8 1) = some t)
    (path : Descends mv Δ (branch b) (.port 9 2) Λ other e) :
    NativeKeyedBetaBody.Compatible mv fuel (branch b) other (.port 8 1) := by
  have edits := NativeKeyedSyntaxStack.path_silent (.of_wellFormed NativeKeyedPairedFrames.wf)
    NativeKeyedPairedFrames.barrier (.inl ⟨_,_,NativeKeyedPairedFrames.body_syntax⟩) path
  have unchanged : (branch b) (some originKey) = other (some originKey) :=
    Option.some.inj (by simpa only [NativeKeyedStackEffects.run] using edits.exact)
  apply NativeKeyedObservedKeys.compatible_of_observed
  intro name mem
  rw [keys_at_success b hit] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact unchanged

theorem cut_avoid
    (path : Descends mv (9::env b) (branch b) (.port 9 2) (locals ++ 9::env b) ctx e)
    (cut : NativeKeyedBetaBody.isCut r2.net key 9 (env b) locals ctx e = true) :
    ∀ n ∈ NativeKeyedBetaScopeDemand.queried mv (argFuel b) ctx (.port 8 1), n ∉ locals := by
  obtain rfl := NativeKeyedPairedFrames.cut_scope path cut
  apply avoid_transfer (fun _ _ eq => eq)
    (of_compatible (compatible_at_success b (paired_read b) path)) (fun _ _ => rfl)
  intro n asked
  rw [owners_at_success b (paired_read b)] at asked
  cases b <;> simp_all <;> omega

/-- Rebuild the existing Core from installer-derived owner alignment.
Neither the old finite alignment theorem nor any computed Core is used. -/
theorem actual_core (b : Bool) : Core r2.net key 9 8 (env b) (argFuel b) (branch b)
    (22+b.toNat) [] (branch b) (.port 9 2) := by
  apply NativeKeyedBetaDemandGate.core_of_sites NativeKeyedPairedFrames.wf NativeKeyedPairedFrames.selected
    (show rawRead r2.net key (22+b.toNat) (9::env b) (branch b) (.port 9 2) =
      some (.lam (.app (.var 1) (.var 1))) by cases b <;> decide +kernel)
  · intro locals other e path reentry
    exact NativeSemanticLexical.compatible_all
      (NativeSemanticLexical.of_syntax (.of_wellFormed NativeKeyedPairedFrames.wf)
        NativeKeyedPairedFrames.body_syntax)
  · intro locals other e path cut
    have comp := compatible_at_success b (paired_read b) path
    exact ⟨comp,safe_transfer comp (NativeKeyedPairedFrames.operand_safe b),cut_avoid path cut⟩

theorem residual : NativeKeyedUseFrontier.Residual r2.net key 9 8 30 [] (fun _ => []) (.pin 0) := by
  change (True ∧ Core r2.net key 9 8 (env false) 23 (branch false)
      22 [] (branch false) (.port 9 2)) ∧
    Core r2.net key 9 8 (env true) 24 (branch true) 23 [] (branch true) (.port 9 2)
  exact ⟨⟨trivial,actual_core false⟩,actual_core true⟩

/-- One physical beta still represents TWO logical source contractions.
This is the original development interface, applied to the new Residual. -/
theorem development : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (NativeRetainedFanNames.labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedUseFrontier.root_develop NativeKeyedPairedFrames.wf beta_fire rfl
    NativeKeyedPairedFrames.nonidentity NativeKeyedPairedFrames.old_root residual
  rw [show beta.negativeId = 8 from rfl,NativeKeyedPairedFrames.logical_count] at result
  exact result

end S8S10.PortOrigin.NativeKeyedCopySyntaxAlignment.Regression
