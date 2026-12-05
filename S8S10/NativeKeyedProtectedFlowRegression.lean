import S8S10.NativeKeyedProtectedFlow
import S8S10.NativeKeyedProtectedInputRegression
import S8S10.NativeKeyedLappCopyRegression

namespace S8S10.PortOrigin.NativeKeyedProtectedFlow.Regression
open NativeKeyedCopiedOperand.Regression
open NativeRetainedFanNames (labelKey)

def xSite : CompiledSiteNames.Name := .site [.body,.fn] (.fork [])
abbrev xKey : LampingReadbackConstruction.ForkKey := .input xSite

theorem touches_actual_request : ¬ NativeKeyedProtectedInput.DisjointStep r1 f1 xKey := by
  intro no
  exact no.2 (by decide +kernel)

theorem displacement : Flow xSite pretrace := by
  refine .cons (edge := fire0) (rest := .cons fire1 .nil) (.inl ?_) (.cons (edge := fire1) (.inr ?_) .nil)
  · constructor <;> decide +kernel
  · exact ⟨rfl,(by decide +kernel),lam_single rfl⟩

/-- The genuinely moved request is still unique, now at its installed
negative front. The strict no-touch invariant excludes this old prefix. -/
theorem unique_after_move :
    ∀ i, (i,.dupNeg) ∈ r2.net.nodes → labelKey r2 i .dupNeg = some xKey → i = 15 := by
  intro i mem seen
  exact compiled closed pretrace displacement mem (by decide +kernel) seen (by decide +kernel)

/-- An actual frozen-copy step breaks the global uniqueness condition,
yet preserves the real keyed root by the independent copy theorem. -/
theorem actual_frozen_boundary :
    (¬ NativeKeyedProtectedInput.UniqueRequest NativeKeyedLappCopy.Regression.r3
        NativeKeyedLappCopy.Regression.originKey) ∧
      NativeBalancedFanRead.rawRead NativeKeyedLappCopy.Regression.r3.net
        (labelKey NativeKeyedLappCopy.Regression.r3) 60 [] (fun _ => []) (.pin 0) =
          some NativeKeyedLappCopy.Regression.afterBeta := by
  have recorded : NativeKeyedFanControl.Recorded NativeKeyedLappCopy.Regression.r2 := by
    intro i tag member
    exact NativeKeyedFanControl.compiled_recorded NativeKeyedLappCopy.Regression.closed
      NativeKeyedLappCopy.Regression.pretrace.steps member
  exact ⟨frozen_splits_key NativeKeyedLappCopy.Regression.fire2 ⟨rfl,rfl⟩ recorded
    NativeKeyedLappCopy.Regression.actual_keys.1,NativeKeyedLappCopy.Regression.post_keyed⟩

end S8S10.PortOrigin.NativeKeyedProtectedFlow.Regression
