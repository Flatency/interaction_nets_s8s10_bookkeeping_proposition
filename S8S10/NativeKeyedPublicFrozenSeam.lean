import S8S10.NativeKeyedPublicEndpoint
import S8S10.NativeKeyedLappBinderSeamRegression

namespace S8S10.PortOrigin.NativeKeyedPublicFrozenSeam
open NativeKeyedLappCopy.Regression
open NativeKeyedPublicEndpoint (Ready)
open NativeCommReachableRoot (Reads)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)
open SourceTableSemantics (Reader Fires)
open Schedule (Trace Steps)

private theorem nochoice (edge : RefFire o r f s) (none_ : f.action.pairing = none) :
    Fires R source r f s :=
  SourceTableSemantics.of_justified edge (by intro _ yes; rw [none_] at yes; cases yes)

theorem prefix_public (R : Reader) : Trace (Fires R source) [f0,f1] r0 r2 :=
  .cons (nochoice fire0 rfl) (.cons (nochoice fire1 rfl) .nil)

theorem copy_public (R : Reader) : Fires R source r2 f2 r3 := nochoice fire2 rfl

theorem last_ready : Ready r2 f2 := by
  constructor <;> intro bad <;> cases bad

/-- Public execution of the real frozen copy needs no additional
readiness fields. It has zero logical beta work and leaves the
finite keyed term unchanged. -/
theorem zero_step (R : Reader) :
    Fires R source r2 f2 r3 ∧ Steps Term.Beta 0 afterBeta afterBeta ∧ Reads r3 (fun _ => []) afterBeta :=
  ⟨copy_public R,.nil,⟨60,post_keyed⟩⟩

theorem dispatcher (R : Reader) :
    ∃ count out, Steps Term.Beta count afterBeta out ∧ Reads r3 (fun _ => []) out :=
  NativeKeyedPublicEndpoint.step closed (prefix_public R) (copy_public R) last_ready ⟨60,old_keyed⟩

/-- At the very same public edge, an actual local binder corridor ends in
the same retained owner and observes the same actual bit in both graphs. -/
theorem local_selected (R : Reader) (b : Bool)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) (env : List Nat) :
    Fires R source r2 f2 r3 ∧ ∃ oldEnd newEnd oldCtx newCtx,
      Descends (rawMove r2.net (labelKey r2)) env ctx (.port (8+b.toNat) 2) env oldCtx oldEnd ∧
      Descends (rawMove r3.net (labelKey r3)) env ctx (.port (8+b.toNat) 2) env newCtx newEnd ∧
      (rawMove r2.net (labelKey r2) oldEnd oldCtx).1 = .binder 1 ∧
      (rawMove r3.net (labelKey r3) newEnd newCtx).1 = .binder 1 ∧
      (oldCtx (some originKey)).head? = some b ∧ (newCtx (some originKey)).head? = some b :=
  ⟨copy_public R,NativeKeyedLappBinderSeam.Regression.actual_function b ctx env⟩

end S8S10.PortOrigin.NativeKeyedPublicFrozenSeam
