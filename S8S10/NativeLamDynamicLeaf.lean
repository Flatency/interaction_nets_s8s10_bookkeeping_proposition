import S8S10.NativeLamDynamicRead
import S8S10.NativeLamDynamicFrameConflict
import S8S10.NativeLamBinderFrameSplit

/-! The precise local branch-confusion boundary of the dynamic transfer.
This concerns a real installed binder front under a specified local stack;
it does not assert that this stack is reached from the public root. -/
namespace S8S10.PortOrigin.NativeLamDynamicLeaf

open NativeBalancedFanRead (rawMove rawRead positions)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamDynamicFrames (Valid Choice)
open FanContext (push)
open FanNativeWires (route)

/-- On a successful copied-binder query, the finite check is about the
single dynamic frame that actually binds this variable. Its index and
uniqueness come from old success, not from a supplied position equality. -/
theorem successful_leaf_check
    (layer : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,next))
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term)
    (checked : NativeLamDynamicCheck.Check r f fuel frames (e,ctx)) :
    ∃ before after new b tail,
      frames = before ++ (f.positiveId,new)::after ∧
      term = .var before.length ∧
      ctx (labelKey r f.negativeId .dupNeg) = b::tail ∧
      new = f.before.nextId+b.toNat := by
  obtain ⟨before,after,new,split,beforeAway,afterAway,termEq⟩ :=
    NativeLamDynamicFrames.actual_binder_frame_split layer hit
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    simp only [NativeLamDynamicCheck.Check,layer] at checked
    cases top : ctx (labelKey r f.negativeId .dupNeg) with
    | nil => simp only [top,ite_true] at checked
    | cons b tail =>
      simp only [top,ite_true] at checked
      have choice : Choice f (before ++ (f.positiveId,new)::after) b := by
        simpa only [split] using checked
      have chosen := (NativeLamDynamicFrames.choice_unique_frame before after beforeAway afterAway).mp choice
      exact ⟨before,after,new,b,tail,split,termEq,rfl,chosen⟩

/-- If the actual binder front receives the opposite branch bit, it selects
a copied owner absent from the currently paired environment. No amount of
fuel repairs this local lookup. The branch condition is therefore about a
specific physical fan-to-binder path, not a global owner renaming. -/
theorem wrong_head_fails (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (choice : Choice f frames b)
    (wire : r.net.HasWire e (.port f.positiveId 1))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (ctx : FanContext.Context NativeLamIdentityRead.Key) (fuel : Nat) :
    rawRead u.net (labelKey u) fuel (frames.map Prod.snd)
      (push (labelKey r f.negativeId .dupNeg) (!b) ctx) e' = none := by
  have wf := reference_compiled_wellFormed closed pre
  have empty : positions (frames.map Prod.snd) (f.before.nextId+(!b).toNat) = [] := by
    apply List.length_eq_zero_iff.mp
    rw [NativeLamPathEnvironment.positions_length_count]
    exact List.count_eq_zero.mpr (NativeLamDynamicFrames.opposite_absent edge act valid choice)
  have exit := NativeLamCopyLocalRead.binder_exit closed pre edge act
    (NativeLamChainPorts.old_binder_mate edge act wf wire transport) (!b) ctx
  have binder := NativeLamCopyLocalRead.selected_binder closed pre edge act (!b) ctx
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,exit]
    cases fuel with
    | zero => rfl
    | succ fuel => simp only [NativeBalancedFanRead.decode.eq_2,binder,empty]

end S8S10.PortOrigin.NativeLamDynamicLeaf
