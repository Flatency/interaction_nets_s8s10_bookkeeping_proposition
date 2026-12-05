import S8S10.NativeKeyedBetaScopeDemand
import S8S10.NativeKeyedUseFrontier

namespace S8S10.PortOrigin.NativeKeyedBetaEmptyFrontier

open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedBodyHeads (Descends)
open NativeKeyedBetaBody (isCut)
open NativeKeyedBetaScopeDemand (queried)
open NativeKeyedFrontierInference (Exterior)
open NativeKeyedUseFrontier (Residual)

/-- An old selected occurrence needs empty-stack readability of its two
operands and collision-free insertion at the actual binder use sites.
Other branches are certified by the same finite syntax traversal. -/
def Checked [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,env,ctx,e =>
    if Readback.mate g e = some (.port j 2) then
      match k with
      | 0 => False
      | l+1 =>
        (∃ bodyEnv t, rawRead g key l bodyEnv (fun _ => []) (.port i 2) = some t) ∧
        (∃ argEnv t, rawRead g key (l+1) argEnv (fun _ => []) (.port j 1) = some t) ∧
        (∀ {ls cutCtx p}, Descends (rawMove g key) (i::env) ctx (.port i 2) (ls ++ i::env) cutCtx p →
          isCut g key i env ls cutCtx p = true →
          ∀ n ∈ queried (rawMove g key) (l+1) cutCtx (.port j 1), n ∉ ls)
    else
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => Checked g key i j k (n::env) next (.port n 2)
      | .application f a => Checked g key i j k env next f ∧ Checked g key i j k env next a
      | .follow q => Checked g key i j k env next q
      | _ => True

/-- Derive the existing residual beta support on the full old frontier.
No predicted target term or target read is used. -/
theorem residual [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (old : rawRead g key fuel env ctx e = some t) (outer : Exterior g key i j fuel env ctx e)
    (checked : Checked g key i j fuel env ctx e) : Residual g key i j fuel env ctx e := by
  induction fuel generalizing env ctx e t with
  | zero => trivial
  | succ k ih =>
    by_cases sel : Readback.mate g e = some (.port j 2)
    · simp only [Checked,Residual,if_pos sel] at checked ⊢
      cases k with
      | zero => contradiction
      | succ l =>
        obtain ⟨b,a,body,arg,_,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live
          (PassiveReadNormal.mate_wire sel) old
        obtain ⟨⟨_,_,be⟩,⟨_,_,ae⟩,noCollision⟩ := checked
        exact NativeKeyedBetaScopeDemand.body_core wf live be body ae arg outer.2.1 noCollision
    · simp only [Checked,Residual,if_neg sel] at checked ⊢
      have kids := outer.2.2
      simp only [if_neg sel] at kids
      have aft := kids.2
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [step] at aft checked ⊢ <;>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at old
      case neg.abstraction n =>
        obtain ⟨b,yes,_⟩ := Option.map_eq_some_iff.mp old
        exact ih yes aft checked
      case neg.application f a =>
        obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp old
        obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
        exact ⟨ih left aft.1 checked.1,ih right aft.2 checked.2⟩
      case neg.follow q => exact ih old aft checked

theorem root_develop (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s) (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t)
    (checked : Checked r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel [] ctx (.pin 0)) :
    ∃ u outFuel, Schedule.Steps Term.Beta
      (NativeKeyedBetaFrontier.count r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx (.pin 0)) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
    cases step with
    | @fire i j p n rhs h rule =>
      obtain rfl := congrArg Action.positive beta
      obtain rfl := congrArg Action.negative beta
      exact h
  exact NativeKeyedUseFrontier.root_develop wf step beta nonidentity old
    (residual wf live old (NativeKeyedFrontierInference.root_exterior wf live old) checked)

end S8S10.PortOrigin.NativeKeyedBetaEmptyFrontier
