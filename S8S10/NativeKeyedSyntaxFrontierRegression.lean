import S8S10.NativeKeyedSyntaxFrontier
import S8S10.NativeKeyedSyntaxCutRegression

namespace S8S10.PortOrigin.NativeKeyedSyntaxFrontier.Regression
open NativeKeyedCopiedOperand.Regression
open NativeKeyedBodyStackHistoryRegression (beta_prefix beta_only)
open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)

private abbrev key := labelKey r2

/-- Shallow finite structural evidence that covers the old caller paths.
At a selected APP, the contents are the physical SyntaxAt certificate;
evaluation cannot replace that field with a read of the reduced net. -/
private def finite : Nat → List Nat → FanContext.Context (Option LampingReadbackConstruction.ForkKey) →
    Endpoint → Prop
  | 0,_,_,_ => False
  | k+1,env,ctx,e =>
    if Readback.mate r2.net e = some (.port 8 2) then
      ∃ w, Compiler.SyntaxAt r2.net (9::env) (.port 9 2) w
    else
      let (v,next) := rawMove r2.net key e ctx
      match v with
      | .abstraction n => finite k (n::env) next (.port n 2)
      | .application f a => finite k env next f ∧ finite k env next a
      | .follow q => finite k env next q
      | _ => True

private theorem finite_provides
    (path : BeforeSelection r2.net key 8 env ctx e targetEnv targetCtx target)
    (selected : Readback.mate r2.net target = some (.port 8 2))
    (whole : finite fuel env ctx e) :
    ∃ w, Compiler.SyntaxAt r2.net (9::targetEnv) (.port 9 2) w := by
  induction path generalizing fuel with
  | here => cases fuel <;> simp_all only [finite,if_pos]
  | lam outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [finite,if_neg outer,step] at whole
      exact ih selected whole
  | fn outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [finite,if_neg outer,step] at whole
      exact ih selected whole.1
  | arg outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [finite,if_neg outer,step] at whole
      exact ih selected whole.2
  | follow outer step rest ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [finite,if_neg outer,step] at whole
      exact ih selected whole

private theorem two_callers : finite 10 [] (fun _ => []) (.pin 0) := by
  change (True ∧ (∃ w, Compiler.SyntaxAt r2.net [9,12,1] (.port 9 2) w)) ∧
    (∃ w, Compiler.SyntaxAt r2.net [9,13,1] (.port 9 2) w)
  exact ⟨⟨trivial,⟨_,NativeKeyedSyntaxCut.Regression.actual_syntax false⟩⟩,
    ⟨_,NativeKeyedSyntaxCut.Regression.actual_syntax true⟩⟩

/-- The real example uses the general compiled frontier specification,
with provider defined only by syntax at the two actual caller paths. -/
theorem compiled_residual :
    NativeKeyedUseFrontier.Residual r2.net key 9 8 30 [] (fun _ => []) (.pin 0) :=
  compiled (appId := 8) closed beta_prefix beta_only fire1 ⟨rfl,rfl⟩ actual_keys.1
    (by decide +kernel) (by unfold Net.HasWire; decide +kernel) (by unfold Net.HasWire; decide +kernel)
    (by decide) selected_live old_root (fun path atSite => finite_provides path atSite two_callers)

theorem compiled_development : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedUseFrontier.root_develop wf2 fire2 rfl nonidentity old_root compiled_residual
  rw [show f2.negativeId = 8 from rfl,logical_count] at result
  exact result

end S8S10.PortOrigin.NativeKeyedSyntaxFrontier.Regression
