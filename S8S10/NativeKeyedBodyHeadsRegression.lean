import S8S10.NativeKeyedBodyHeads
import S8S10.NativeKeyedBetaFrontierRegression

/-! Reuse the actual two existing closed-source histories. The new theorem
covers every descendant of the selected old body, without enumerating paths
or rerunning a head-support checker. -/
namespace S8S10.PortOrigin.NativeKeyedBodyHeads.Regression
open NativeBalancedFanRead (rawRead)
open NativeBetaReadableDevelopment.Witness
open NativeKeyedBetaFrontier.Regression (empty)

private theorem live_of_fire (fire : RefFire o r f s) (beta : f.action = ⟨.lam,.app,none⟩) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    exact live

def oldBody : Term := .app (.var 2) (.var 0)

private theorem ordinary_body (b) : DemandTransparentRead.readAt (once b).net 16
    [secondLam b,2,1] (.port (secondLam b) 2) = some oldBody := by
  cases b <;> decide +kernel

private theorem keyed_body (b) : rawRead (once b).net (NativeRetainedFanNames.labelKey (once b)) 16
    [secondLam b,2,1] empty (.port (secondLam b) 2) = some oldBody := by
  cases b <;> decide +kernel

/-- Reachable via the existing compiled prefix; every actual non-cut body
cursor has a retained head. No per-cursor stack agreement is supplied. -/
theorem actual_body_heads (b)
    (path : Descends (NativeBalancedFanRead.rawMove (once b).net (NativeRetainedFanNames.labelKey (once b)))
      [secondLam b,2,1] empty (.port (secondLam b) 2) (locals ++ [secondLam b,2,1]) ctx e)
    (notCut : NativeKeyedBetaBody.isCut (once b).net (NativeRetainedFanNames.labelKey (once b))
      (secondLam b) [2,1] locals ctx e = false) :
    NativeBetaBodySubstitution.headKept (once b).net (secondLam b) (secondApp b) e = true := by
  have live := live_of_fire (second_fire b) rfl
  exact descendant_head_of_ordinary
    ((first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b))) live
    (ordinary_body b) (keyed_body b) path notCut

end S8S10.PortOrigin.NativeKeyedBodyHeads.Regression
