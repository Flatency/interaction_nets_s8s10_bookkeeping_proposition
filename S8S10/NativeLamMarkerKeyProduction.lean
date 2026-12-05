import S8S10.NativeAppCopyKeys
import S8S10.NativeLamCopyKeys
import S8S10.NativeLamBalancedFrontWitness

/-! The actual producer chain behind both marker-restoration corridors.
    Birth equalities come from general native-copy theorems, and older
    fronts persist by actual survivor traces. Final keys are not obtained
    by recomputing the fixture's terminal history or by assuming same-key. -/
namespace S8S10.PortOrigin.NativeLamMarkerKeyProduction

open NativeRetainedFanNames (labelKey labelKey_survives_trace)
open NativeLamBalancedFrontWitness

private theorem prefix1 : Schedule.Steps (RefStep oracle) 1 (refInit (fun _ => true) source) s1 :=
  .cons ⟨f0,fire0⟩ .nil
private theorem prefix2 : Schedule.Steps (RefStep oracle) 2 (refInit (fun _ => true) source) s2 :=
  prefix1.snoc ⟨f1,fire1⟩
private theorem prefix3 : Schedule.Steps (RefStep oracle) 3 (refInit (fun _ => true) source) s3 :=
  prefix2.snoc ⟨f2,fire2⟩
private theorem prefix4 : Schedule.Steps (RefStep oracle) 4 (refInit (fun _ => true) source) s4 :=
  prefix3.snoc ⟨f3,fire3⟩

/-- The first lambda copy produces positive 12 and negative 13 from the
    actual retained request at negative 4. -/
theorem lam1_keys :
    labelKey s2 12 .dupPos = labelKey s1 4 .dupNeg ∧
    labelKey s2 13 .dupNeg = labelKey s1 4 .dupNeg :=
  NativeLamCopyKeys.front_keys_of_steps closed prefix1 fire1 rfl

/-- The first APP copy consumes positive 12 and produces negative 16 and
    positive 17 with that same actual producer key. -/
theorem app2_keys :
    labelKey s3 16 .dupNeg = labelKey s2 12 .dupPos ∧
    labelKey s3 17 .dupPos = labelKey s2 12 .dupPos :=
  NativeAppCopyKeys.front_keys_of_steps closed prefix2 fire2 rfl

/-- The second lambda copy consumes negative 16 and produces positive 20
    and negative 21 with its actual key. -/
theorem lam3_keys :
    labelKey s4 20 .dupPos = labelKey s3 16 .dupNeg ∧
    labelKey s4 21 .dupNeg = labelKey s3 16 .dupNeg :=
  NativeLamCopyKeys.front_keys_of_steps closed prefix3 fire3 rfl

/-- The second APP copy consumes positive 20 and produces negative 24 and
    positive 25 with its actual key. -/
theorem app4_keys :
    labelKey s5 24 .dupNeg = labelKey s4 20 .dupPos ∧
    labelKey s5 25 .dupPos = labelKey s4 20 .dupPos :=
  NativeAppCopyKeys.front_keys_of_steps closed prefix4 fire4 rfl

/-- All five surviving fronts inherit the same initial retained request
    through these four real copy events. The three earlier newborns are
    connected to the final state by actual non-consuming firing traces. -/
theorem produced_keys :
    labelKey s5 13 .dupNeg = labelKey s1 4 .dupNeg ∧
    labelKey s5 17 .dupPos = labelKey s1 4 .dupNeg ∧
    labelKey s5 21 .dupNeg = labelKey s1 4 .dupNeg ∧
    labelKey s5 24 .dupNeg = labelKey s1 4 .dupNeg ∧
    labelKey s5 25 .dupPos = labelKey s1 4 .dupNeg := by
  have keep13 := labelKey_survives_trace (n := 13) (tag := .dupNeg)
    (.cons fire2 (.cons fire3 (.cons fire4 .nil))) (by decide +kernel) (by
      intro f member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl <;> decide +kernel)
  have keep17 := labelKey_survives_trace (n := 17) (tag := .dupPos)
    (.cons fire3 (.cons fire4 .nil)) (by decide +kernel) (by
      intro f member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl <;> decide +kernel)
  have keep21 := labelKey_survives_trace (n := 21) (tag := .dupNeg)
    (.cons fire4 .nil) (by decide +kernel) (by
      intro f member
      obtain rfl := List.mem_singleton.mp member
      decide +kernel)
  have from16 := app2_keys.1.trans lam1_keys.1
  have from20 := lam3_keys.1.trans from16
  exact ⟨keep13.trans lam1_keys.2,
    keep17.trans (app2_keys.2.trans lam1_keys.1),
    keep21.trans (lam3_keys.2.trans from16),
    app4_keys.1.trans from20,app4_keys.2.trans from20⟩

/-- Only the initial request is directly decoded; the final fronts above
    were related to it by birth and survival theorems. -/
theorem entry_key : labelKey s1 4 .dupNeg = some requestKey := rfl

/-- The final concrete key names are consequences of the producer chain. -/
theorem produced_key_names :
    labelKey s5 13 .dupNeg = some requestKey ∧
    labelKey s5 17 .dupPos = some requestKey ∧
    labelKey s5 21 .dupNeg = some requestKey ∧
    labelKey s5 24 .dupNeg = some requestKey ∧
    labelKey s5 25 .dupPos = some requestKey := by
  simpa only [entry_key] using produced_keys

end S8S10.PortOrigin.NativeLamMarkerKeyProduction
