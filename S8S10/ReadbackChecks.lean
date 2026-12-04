import S8S10.Readback

namespace S8S10.ReadbackChecks

/-- λx.λy.x x, with an unused y and both references to x routed through a real DUP−. -/
private def sharedOuter (active : Bool) : Net Tag :=
  ⟨[(11,.lam), (19,.lam), (23, if active then .app else .lapp), (30,.dupNeg), (31,.eraNeg)],
   [(.pin 0,.port 11 0), (.port 11 2,.port 19 0), (.port 19 1,.port 31 0),
    (.port 19 2,.port 23 (if active then 2 else 0)), (.port 11 1,.port 30 0),
    (.port 30 1,.port 23 (if active then 0 else 2)), (.port 30 2,.port 23 1)]⟩

private def expected : Term := .lam (.lam (.app (.var 1) (.var 1)))

example : (sharedOuter true).WellFormed nativeSignature [.neg] := by decide
example : (sharedOuter false).WellFormed nativeSignature [.neg] := by decide
example : ReadsRoot (sharedOuter true) expected := ⟨5, by decide⟩
example : ReadsRoot (sharedOuter false) expected := ⟨5, by decide⟩
example : GraphReadsRoot (graphOf (sharedOuter true)) expected := by
  exact (show ReadsRoot (sharedOuter true) expected from ⟨5, by decide⟩)
example : ¬ ReadsRoot (sharedOuter true) (.lam (.lam (.app (.var 0) (.var 0)))) := by
  intro wrong
  have h := ReadsRoot.unique (show ReadsRoot (sharedOuter true) expected from ⟨5, by decide⟩) wrong
  contradiction

-- An outstanding root demand has no syntax case. Compilation alone does not expose the answer.
example : Readback.readAt (frozenRoot (.lam (.var 0))) 10 [] (.pin 0) = none := by decide

end S8S10.ReadbackChecks
