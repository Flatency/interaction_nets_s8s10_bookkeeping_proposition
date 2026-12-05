import S8S10.NativeKeyedBirthFreeHistory
import S8S10.NativeKeyedCopiedOperandRegression
import S8S10.SourceTableSemanticsCore

namespace S8S10.PortOrigin.NativeKeyedBirthFreeHistory.Regression
open NativeKeyedCopiedOperand.Regression (r0 source closed afterOuter originKey)
open NativeAnnLastWitness (advance oracle)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open SourceTableSemantics (Reader Fires)
open Schedule (Trace Steps)

def a0 := frameOf oracle r0 1 0 .lam .nfrcNeg
def s1 := advance r0 1 0 .lam .nfrcNeg
def a1 := frameOf oracle s1 3 2 .lam .app
def s2 := advance s1 3 2 .lam .app
def a2 := frameOf oracle s2 7 6 .lam .dupNeg
def s3 := advance s2 7 6 .lam .dupNeg
def a3 := frameOf oracle s3 9 8 .lam .app
def s4 := advance s3 9 8 .lam .app

private theorem d0 : RefFire oracle r0 a0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem d1 : RefFire oracle s1 a1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem d2 : RefFire oracle s2 a2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem d3 : RefFire oracle s3 a3 s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

private theorem pre : Trace (RefFire oracle) [a0,a1] r0 s2 := .cons d0 (.cons d1 .nil)
private theorem birth_free : ∀ f ∈ [a0,a1], NoNegativeBirth f := by
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> unfold NoNegativeBirth <;> decide +kernel

private theorem selected : ActiveAt nativeSignature s3.net 9 8 .lam .app := by
  unfold ActiveAt Net.HasWire; decide +kernel

theorem not_beta_only : a0.action ≠ ⟨.lam,.app,none⟩ := by decide

private theorem actual_syntax (b : Bool) :
    Compiler.SyntaxAt s3.net [9,15+b.toNat,12] (.port 9 2) (.app (.var 0) (.var 0)) := by
  have nd : ([9,15+b.toNat,12] : List Nat).Nodup := by cases b <;> decide
  refine .app (id := 10) (by decide +kernel) (by unfold Net.HasWire; decide +kernel) ?_ ?_
  · exact .var nd rfl (by decide +kernel)
      (.via (id := 11) (by unfold Net.HasWire; decide +kernel) (.inl rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))
  · exact .var nd rfl (by decide +kernel)
      (.via (id := 11) (by unfold Net.HasWire; decide +kernel) (.inr rfl) (by decide +kernel)
        (.direct (by unfold Net.HasWire; decide +kernel)))

private theorem both : BoundedSites s3.net (labelKey s3) 9 8 12 [] (fun _ => []) (.pin 0) := by
  change (True ∧ (∃ w, Compiler.SyntaxAt s3.net [9,15,12] (.port 9 2) w)) ∧
    (∃ w, Compiler.SyntaxAt s3.net [9,16,12] (.port 9 2) w)
  exact ⟨⟨trivial,⟨_,actual_syntax false⟩⟩,⟨_,actual_syntax true⟩⟩

private theorem old : rawRead s3.net (labelKey s3) 30 [] (fun _ => []) (.pin 0) = some afterOuter := by
  decide +kernel

/-- Actual NFRC propagation before the outer β is outside the older
beta-only premise. The same term's old selected frontier is derived
using the mixed rule history, not computed as a proposition. -/
theorem residual :
    NativeKeyedUseFrontier.Residual s3.net (labelKey s3) 9 8 30 [] (fun _ => []) (.pin 0) :=
  mixed_frontier (appId := 8) (name := originKey) closed pre birth_free d2 ⟨rfl,rfl⟩ (by decide +kernel)
    (by decide +kernel) (by unfold Net.HasWire; decide +kernel) (by unfold Net.HasWire; decide +kernel)
    (by decide) selected old (fun path sel => both.provides path sel)

private theorem nonfan (edge : RefFire oracle r f s) (none_ : f.action.pairing = none) :
    Fires R source r f s :=
  SourceTableSemantics.of_justified edge (by intro bit eq; rw [none_] at eq; cases eq)

theorem actual_public (R : Reader) : Trace (Fires R source) [a0,a1,a2,a3] r0 s4 :=
  .cons (nonfan d0 rfl) (.cons (nonfan d1 rfl) (.cons (nonfan d2 rfl) (.cons (nonfan d3 rfl) .nil)))

theorem two (R : Reader) : Fires R source s3 a3 s4 ∧
    ∃ u fuel, Steps Term.Beta 2 afterOuter u ∧ rawRead s4.net (labelKey s4) fuel [] (fun _ => []) (.pin 0) = some u := by
  have wf := reference_compiled_wellFormed closed (pre.append (.cons d2 .nil)).steps
  have result := NativeKeyedUseFrontier.root_develop wf d3 rfl (by unfold Net.HasWire; decide +kernel) old residual
  have count : NativeKeyedBetaFrontier.count s3.net (labelKey s3) a3.negativeId 30
    (fun _ => []) (.pin 0) = 2 := by decide +kernel
  rw [count] at result
  exact ⟨nonfan d3 rfl,result⟩

end S8S10.PortOrigin.NativeKeyedBirthFreeHistory.Regression
