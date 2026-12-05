import S8S10.NativeLamSyntaxCheck
import S8S10.NativeLamNonfrontWitness
import S8S10.NativeLamDynamicRead

namespace S8S10.PortOrigin.NativeLamSyntaxCheck.Regression
open NativeLamFanBodyWitness
open NativeLamNonfrontWitness (requestKey request_record request_decoded)
open NativeLamDynamicCheck (Check)
open NativeLamDynamicFrames (Choice)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawRead)
open FanContext (push)
open LampingReadbackConstruction (ForkKey)

private abbrev Ctx := FanContext.Context (Option ForkKey)

private theorem body : Compiler.SyntaxAt s1.net [5] (.port 5 2) (.app (.var 0) (.var 0)) := by
  refine .app (id := 6) retained_nodes.1 old_body_wires.1 ?_ ?_
  · exact .var (by decide) rfl (by decide +kernel)
      (.via (id := 7) old_body_wires.2.1 (.inl rfl) retained_nodes.2.1 (.direct old_body_wires.2.2.2))
  · exact .var (by decide) rfl (by decide +kernel)
      (.via (id := 7) old_body_wires.2.2.1 (.inr rfl) retained_nodes.2.1 (.direct old_body_wires.2.2.2))

private theorem actual_copy : ActiveAt nativeSignature s1.net 5 4 .lam .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel

private theorem branch (b : Bool) (ctx : Ctx) :
    Check s1 f1 fuel [(5,8+b.toNat)] (.port 5 2,push (some requestKey) b ctx) := by
  have wf := reference_compiled_wellFormed closed pre
  have prefer : Choice f1 [(5,8+b.toNat)] b := Choice.cons_copied Choice.nil
  apply syntax_check (.of_wellFormed wf) actual_copy request_record request_decoded body prefer
  change ((push (some requestKey) b ctx) (some requestKey)).head? = some b
  simp [push]

/-- The old whole-root dynamic Check is assembled from the two real
selected branches. No test of a post-copy read is used to prove it. -/
theorem root_checked (ctx : Ctx) : Check s1 f1 10 [] (.pin 0,ctx) := by
  change Check s1 f1 6 [(5,8)] (.port 5 2,push (some requestKey) false ctx) ∧
    Check s1 f1 6 [(5,9)] (.port 5 2,push (some requestKey) true ctx)
  exact ⟨branch false ctx,branch true ctx⟩

theorem old_read :
    rawRead s1.net (labelKey s1) 10 [] (fun _ => []) (.pin 0) =
      some (.app copiedTerm copiedTerm) := by decide +kernel

theorem root_preserved :
    ∃ fuel, rawRead s2.net (labelKey s2) fuel [] (fun _ => []) (.pin 0) =
      some (.app copiedTerm copiedTerm) :=
  NativeLamDynamicRead.boundary_forward closed pre fire1 rfl old_read (root_checked (fun _ => []))

end S8S10.PortOrigin.NativeLamSyntaxCheck.Regression
