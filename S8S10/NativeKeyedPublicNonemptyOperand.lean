import S8S10.NativeKeyedPublicEndpoint
import S8S10.NativeKeyedCopiedOperandRegression
import S8S10.NativeKeyedBirthFreeHistory
import S8S10.NativeNormalSyntaxPrefixRegression

/-! The empty-operand limitation occurs on an actual original public
trace, for every reader. These three steps do not consult pairing
reports. The final non-direct beta still satisfies the integrated old
certificate and is not a counterexample to its public correctness. -/
namespace S8S10.PortOrigin.NativeKeyedPublicNonemptyOperand

open NativeKeyedCopiedOperand.Regression
open NativeKeyedPublicEndpoint (Ready)
open NativeCommReachableRoot (Reads)
open SourceTableSemantics (Reader Fires)
open Schedule (Trace Steps)
open NativeBalancedFanRead (rawRead)

private theorem nonfan (edge : RefFire o r f s) (no : f.action.pairing = none) : Fires R t r f s :=
  SourceTableSemantics.of_justified edge (by intro bit selected; rw [no] at selected; cases selected)

theorem prefix_public (R : Reader) :
    Trace (Fires R source) [f0,f1] r0 r2 :=
  .cons (nonfan fire0 rfl) (.cons (nonfan fire1 rfl) .nil)

theorem beta_public (R : Reader) : Fires R source r2 f2 r3 :=
  nonfan fire2 rfl

private theorem source_sites :
    NativeKeyedBirthFreeHistory.BoundedSites r2.net
      (NativeRetainedFanNames.labelKey r2) 9 8 10 [] (fun _ => []) (.pin 0) := by
  change (True ∧ (∃ w, Compiler.SyntaxAt r2.net [9,12,1] (.port 9 2) w)) ∧
    (∃ w, Compiler.SyntaxAt r2.net [9,13,1] (.port 9 2) w)
  exact ⟨⟨trivial,⟨_,NativeNormalSyntaxPrefix.Regression.actual_body false⟩⟩,
    ⟨_,NativeNormalSyntaxPrefix.Regression.actual_body true⟩⟩

/-- The selected lexical body certificates come from the original
whole compiler syntax, transported through the actual first beta and
lambda copy. The old support is not a local syntax assumption or a
computed Residual. -/
theorem source_residual : NativeKeyedUseFrontier.Residual r2.net
    (NativeRetainedFanNames.labelKey r2) 9 8 30 [] (fun _ => []) (.pin 0) :=
  NativeKeyedSyntaxFrontier.compiled (appId := 8) closed
    NativeKeyedBodyStackHistoryRegression.beta_prefix NativeKeyedBodyStackHistoryRegression.beta_only
    fire1 ⟨rfl,rfl⟩ actual_keys.1 (by decide +kernel)
    (by unfold Net.HasWire; decide +kernel) (by unfold Net.HasWire; decide +kernel)
    (by decide) selected_live old_root (fun path found => source_sites.provides path found)

theorem last_ready : Ready r2 f2 := by
  constructor
  · intro _ _ term seen
    obtain ⟨_,read⟩ := seen
    have same := NativeKeyedOrdinaryRead.decode_unique read old_root
    subst term
    exact ⟨30,old_root,source_residual⟩
  · intro wrong
    cases wrong
  · intro wrong
    cases wrong

/-- At two actual branch contexts the old operand reads; the empty-stack
cursor is impossible at all fuel. This is the exact local certificate
obstruction, not a failure of the physical beta or its final observation. -/
theorem public_limit (R : Reader) :
    Trace (Fires R source) [f0,f1,f2] r0 r3 ∧
    (∀ b, rawRead r2.net (NativeRetainedFanNames.labelKey r2) 2 [12+b.toNat,1]
      (branch b) (.port 8 1) = some (.var 0)) ∧
    (∀ fuel env, rawRead r2.net (NativeRetainedFanNames.labelKey r2) fuel env
       (fun _ => []) (.port 8 1) = none) :=
  ⟨(prefix_public R).append (.cons (beta_public R) .nil),
    operand_at_actual_stack,operand_empty_impossible⟩

/-- The original public dispatcher consumes the real readiness proof for
this non-direct beta, despite its nonempty operand requirement. -/
theorem dispatcher (R : Reader) :
    ∃ count out, Steps Term.Beta count afterOuter out ∧ Reads r3 (fun _ => []) out :=
  NativeKeyedPublicEndpoint.step closed (prefix_public R) (beta_public R) last_ready ⟨30,old_root⟩

theorem exact_two (R : Reader) :
    Fires R source r2 f2 r3 ∧
      ∃ out, Steps Term.Beta 2 afterOuter out ∧ Reads r3 (fun _ => []) out := by
  have next := NativeKeyedUseFrontier.root_develop wf2 fire2 rfl nonidentity old_root source_residual
  rw [show f2.negativeId = 8 from rfl,logical_count] at next
  obtain ⟨out,fuel,steps,read⟩ := next
  exact ⟨beta_public R,out,steps,⟨fuel,read⟩⟩

end S8S10.PortOrigin.NativeKeyedPublicNonemptyOperand
