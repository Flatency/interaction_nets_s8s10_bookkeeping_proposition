import S8S10.NativeKeyedProtectedInput
import S8S10.NativeKeyedCopiedOperandRegression
import S8S10.SourceTableSemanticsCore

namespace S8S10.PortOrigin.NativeKeyedProtectedInput.Regression
open NativeKeyedCopiedOperand.Regression
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open SourceTableSemantics (Fires Reader)
open Schedule (Trace)

def protectedSite : CompiledSiteNames.Name := .site [.body,.arg,.body,.fn] (.fork [])
abbrev protectedKey : ForkKey := .input protectedSite

/-- The actual earlier λ-copy creates a new negative front. The older
birth-free class genuinely does not apply. -/
theorem creates_negative : ¬ NativeKeyedBirthFreeHistory.NoNegativeBirth f1 := by
  unfold NativeKeyedBirthFreeHistory.NoNegativeBirth
  decide +kernel

theorem key_untouched : Avoids protectedKey pretrace := by
  refine .cons (edge := fire0) (rest := .cons fire1 .nil) ?_ (.cons (edge := fire1) ?_ .nil)
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel

theorem resident : (11,.dupNeg) ∈ r2.net.nodes ∧ labelKey r2 11 .dupNeg = some protectedKey := by
  decide +kernel

theorem unique_after_unrelated_copy :
    ∀ i, (i,.dupNeg) ∈ r2.net.nodes → labelKey r2 i .dupNeg = some protectedKey → i = 11 := by
  intro i mem named
  exact compiled closed pretrace key_untouched mem resident.1 named resident.2

theorem actual_public_prefix (R : Reader) : Trace (Fires R source) [f0,f1] r0 r2 := by
  have nonfan {r s f} (edge : RefFire NativeAnnLastWitness.oracle r f s)
      (no : f.action.pairing = none) : Fires R source r f s := by
    apply SourceTableSemantics.of_justified edge
    intro _ eq
    rw [no] at eq
    cases eq
  exact .cons (nonfan fire0 rfl) (.cons (nonfan fire1 rfl) .nil)

end S8S10.PortOrigin.NativeKeyedProtectedInput.Regression
