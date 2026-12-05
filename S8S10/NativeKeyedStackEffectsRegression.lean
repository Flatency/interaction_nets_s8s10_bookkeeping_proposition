import S8S10.NativeKeyedStackEffects
import S8S10.NativeAnnLastRetained

namespace S8S10.PortOrigin.NativeKeyedStackEffects.Regression

open NativeAnnLastWitness (s2)
open NativeAnnLastRetained (originKey)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context)

private abbrev key := labelKey s2
private abbrev tested : Option ForkKey := some originKey
private def next₁ (ctx : Context (Option ForkKey)) := (rawMove s2.net key (.port 12 2) ctx).2
private def next₂ (ctx : Context (Option ForkKey)) := (rawMove s2.net key (.port 15 0) (next₁ ctx)).2

/-- The actual binder-return corridor of the compiled copied-window
uses a matching push/pop. It preserves any pre-existing tail at the
tested producer key; no empty-context or ordinary-read hypothesis. -/
theorem actual_return (ctx : Context (Option ForkKey)) :
    PathEdits s2.net key tested ctx (.port 12 2) (next₂ ctx) (.port 14 1)
      [.push false,.pop false] := by
  have first : rawMove s2.net key (.port 12 2) ctx = (.follow (.port 15 0),next₁ ctx) := rfl
  have second : rawMove s2.net key (.port 15 0) (next₁ ctx) = (.follow (.port 14 1),next₂ ctx) := rfl
  exact .next first .follow (.next second .follow .here)

theorem actual_restores (ctx : Context (Option ForkKey)) : next₂ ctx tested = ctx tested := by
  have run := (actual_return ctx).exact
  simpa [NativeKeyedStackEffects.run] using (Option.some.inj run).symm

/-- A pop followed by a different push is not neutral merely because its
net stack height is zero. This is a path-algebra diagnostic, not a
scheduling reachability claim. -/
theorem replacement_observed :
    normalize [.pop false,.push true] = some ⟨[false],[true]⟩ ∧
    ¬ ∀ tail : List Bool, ([false]++tail).take 1 = ([true]++tail).take 1 := by
  refine ⟨rfl,?_⟩
  intro h
  have impossible := (uniform_prefix_iff 1 [false] [true]).mp h
  cases impossible

end S8S10.PortOrigin.NativeKeyedStackEffects.Regression
