import S8S10.NativeKeyedUseSurvival

/-! Whole-root adapter: successful old reading supplies the operand and
the exterior supplies its scope exclusion. Only residual body Core is checked. -/
namespace S8S10.PortOrigin.NativeKeyedUseFrontier
open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedUseSurvival (Core)
open NativeKeyedFrontierInference (Exterior Bodies)

/-- No exterior heads, no use/child survival, and no body-root cut guard.
The only selected obligations are the old Core checks. -/
def Residual [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,env,ctx,e =>
    if Readback.mate g e = some (.port j 2) then
      match k with
      | 0 => False
      | l+1 => Core g key i j env (l+1) ctx l [] ctx (.port i 2)
    else
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => Residual g key i j k (n :: env) next (.port n 2)
      | .application f a => Residual g key i j k env next f ∧ Residual g key i j k env next a
      | .follow q => Residual g key i j k env next q
      | _ => True

instance residualDecidable [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j fuel : Nat) (env) (ctx) (e) :
    Decidable (Residual g key i j fuel env ctx e) := by
  induction fuel generalizing env ctx e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ env ctx e, Decidable (Residual g key i j k env ctx e) := ih
    dsimp only [Residual]
    split
    · cases k <;> dsimp only <;> infer_instance
    · cases (rawMove g key e ctx).1 <;> dsimp only <;> infer_instance

/-- The earlier automatic exterior invariant supplies each selected
occurrence's scope. Its successful old decode supplies the needed argument. -/
theorem infer_bodies [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (hit : rawRead g key fuel env ctx e = some t) (outer : Exterior g key i j fuel env ctx e)
    (residual : Residual g key i j fuel env ctx e) : Bodies g key i j fuel env ctx e := by
  induction fuel generalizing env ctx e t with
  | zero => trivial
  | succ k ih =>
    by_cases selected : Readback.mate g e = some (.port j 2)
    · simp only [Residual,Bodies,if_pos selected] at residual ⊢
      cases k with
      | zero => contradiction
      | succ l =>
        obtain ⟨b,a,_,arg,_,_⟩ := NativeKeyedBetaLeaf.beta_decompose wf live
          (PassiveReadNormal.mate_wire selected) hit
        exact ⟨NativeKeyedUseSurvival.core_supported wf live nonidentity arg outer.2.1 residual,
          NativeKeyedUseSurvival.body_notCut nonidentity⟩
    · simp only [Residual,Bodies,if_neg selected] at residual ⊢
      have exterior := outer.2.2
      simp only [if_neg selected] at exterior
      have children := exterior.2
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v with
      | stuck | binder => simp only [step]
      | abstraction n =>
        simp only [step] at children residual ⊢
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        obtain ⟨b,read,_⟩ := Option.map_eq_some_iff.mp hit
        exact ih read children residual
      | application f a =>
        simp only [step] at children residual ⊢
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨arg,right,_⟩ := Option.map_eq_some_iff.mp rest
        exact ⟨ih left children.1 residual.1,ih right children.2 residual.2⟩
      | follow q =>
        simp only [step] at children residual ⊢
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        exact ih hit children residual

/-- Actual physical firing, same finite logical occurrence count, strictly
fewer support obligations. No expected post-read term is a premise. -/
theorem root_develop (wf : r.net.WellFormed nativeSignature [.neg]) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2))
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t)
    (residual : Residual r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel [] ctx (.pin 0)) :
    ∃ u outFuel, Schedule.Steps Term.Beta
      (NativeKeyedBetaFrontier.count r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx (.pin 0)) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .app := by
    cases fire with
    | @fire i j p n rhs live rule =>
      obtain rfl := congrArg Action.positive beta
      obtain rfl := congrArg Action.negative beta
      exact live
  have outer := NativeKeyedFrontierInference.root_exterior wf live hit
  exact NativeKeyedFrontierInference.root_develop wf fire beta hit
    (infer_bodies wf live nonidentity hit outer residual)

end S8S10.PortOrigin.NativeKeyedUseFrontier
