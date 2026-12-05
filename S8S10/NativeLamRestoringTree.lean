import S8S10.NativeLamProducerPending
import S8S10.NativeLamRetainedBinderRead

/-! A finite old-only producer class. APP function children may finish
while the bit is pending, provided they query retained binders only. APP
argument children return the physically recorded bit before continuation.
Terminal ordinary body trees have no head, Choice, Check or read fields. -/
namespace S8S10.PortOrigin.NativeLamRestoringTree
open NativeBalancedFanRead (rawMove rawRead action)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (Key)
open NativeLamFramePositions (Frames)
open NativeLamLatestCopiedFrame (Tracked count_one_of_binder_success)
open NativeLamDynamicFrames (Valid)
open NativeLamDynamicCheck (Check)
open NativeLamRetainedBinderRead (OnlyRetainedBinders check_of_only_retained)
open NativeLamBodyTreeRead (BodyTree)
open NativeLamProducerPending (AppProgress AppLamProgress)
open FanContext (Context push)
open FanNativeWires (route)

/-- An ordinary syntax tree converts the entry invariant into the dynamic
check. A copied-binder leaf derives its unique branch from old success. -/
theorem ordinary_checked (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (request : labelKey r f.negativeId .dupNeg = q)
    (tree : BodyTree r f e) (tracked : Tracked f q frames ctx)
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term) :
    Check r f fuel frames (e,ctx) := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  induction tree generalizing fuel frames ctx term with
  | @outer e wire =>
    have layer : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
      simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,
        (NativeLamIdentityPorts.old_labels edge act wf).1,Option.map_some]
      rfl
    obtain ⟨b,tail,top,choice⟩ := tracked.choice_of_count_one (count_one_of_binder_success layer hit)
    cases fuel with
    | zero => contradiction
    | succ fuel => simpa only [Check,layer,ite_true,request,top] using choice
  | @binder n e live hp hn wire =>
    have layer : rawMove r.net (labelKey r) e ctx = (.binder n,ctx) := by
      simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg live,Option.map_some]
      rfl
    cases fuel with
    | zero => contradiction
    | succ fuel => simp only [Check,layer,if_neg hp]
  | @lam n e live hp hn wire body ih =>
    have layer : rawMove r.net (labelKey r) e ctx = (.abstraction n,ctx) := by
      simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg live,Option.map_some]
      rfl
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,layer] at hit
      obtain ⟨value,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
      simp only [Check,layer,if_neg hp]
      exact ih (.kept hp tracked) bodyHit
  | @app n e live hp hn wire fn arg ihFn ihArg =>
    have layer : rawMove r.net (labelKey r) e ctx =
        (.application (.port n 0) (.port n 1),ctx) := by
      simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg live,Option.map_some]
      rfl
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,layer] at hit
      obtain ⟨fnValue,fnHit,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨argValue,argHit,_⟩ := Option.map_eq_some_iff.mp rest
      simp only [Check,layer]
      exact ⟨ihFn tracked fnHit,ihArg tracked argHit⟩
  | @lapp n e live hp hn wire fn arg ihFn ihArg =>
    have layer : rawMove r.net (labelKey r) e ctx =
        (.application (.port n 2) (.port n 1),ctx) := by
      simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg live,Option.map_some]
      rfl
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,layer] at hit
      obtain ⟨fnValue,fnHit,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨argValue,argHit,_⟩ := Option.map_eq_some_iff.mp rest
      simp only [Check,layer]
      exact ⟨ihFn tracked fnHit,ihArg tracked argHit⟩

/-- An actual application is a retained node relative to LAM-copy, so its
function entrance has a defined unchanged route. No separate ID guard is
needed for the pending function-child bridge. -/
theorem application_function_route (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (move : rawMove r.net (labelKey r) e ctx = (.application fn arg,next)) :
    route .lam f.positiveId f.negativeId f.before.nextId fn = some fn := by
  obtain ⟨n,slot,tag,mate,label⟩ := NativeLamObservedGeometry.raw_nonstuck move (by intro bad; cases bad)
  have hp : n ≠ f.positiveId := by
    intro same
    subst n
    have lab := (NativeLamIdentityPorts.old_labels edge act wf).1
    rcases slot with _ | _ | slot <;>
      simp [rawMove,mate,lab,action,NativeOrdinaryComponentRead.classify] at move
  have hn : n ≠ f.negativeId := by
    intro same
    subst n
    have lab := (NativeLamIdentityPorts.old_labels edge act wf).2
    rcases slot with _ | _ | _ | slot <;>
      simp [rawMove,mate,lab,action,NativeOrdinaryComponentRead.classify] at move
  obtain ⟨childSlot,rfl⟩ := NativeLamObservedGeometry.raw_child_port mate move NativeLamNonfrontPath.Child.app_fn
  exact NativeLamChainPorts.route_retained_port hp hn childSlot

/-- A structural class of real old producer blocks, closed by ordinary
syntax trees. The key is fixed to the current target request by checked.
Macro builders are supplied by actual producer births/survival, not by
terminal stack tests. Function branches are explicitly covered separately. -/
inductive Tree (r : RefState) (f : Frame) (q : Key) : Endpoint → Prop where
  | leaf (ordinary : BodyTree r f e) : Tree r f q e
  | app (producer : Frame)
      (build : ∀ (frames : Frames) (ctx : Context Key) (b : Bool) (tail : List Bool),
        ctx q = b::tail → Tracked f q frames ctx →
        AppProgress (rawMove r.net (labelKey r)) f q frames producer b tail e ctx)
      (functions : ∀ (b : Bool) (fuel : Nat) (ctx : Context Key),
        OnlyRetainedBinders r f fuel (.port (producer.before.nextId+b.toNat) 0,ctx))
      (rest : Tree r f q (.port (producer.before.nextId+2) 0)) : Tree r f q e
  | appLam (producer lam : Frame)
      (build : ∀ (frames : Frames) (ctx : Context Key) (b : Bool) (tail : List Bool),
        ctx q = b::tail → Tracked f q frames ctx →
        AppLamProgress (rawMove r.net (labelKey r)) f q frames producer lam b tail e ctx)
      (retained : ∀ b : Bool, lam.before.nextId+b.toNat ≠ f.positiveId)
      (functions : ∀ (b : Bool) (fuel : Nat) (ctx : Context Key),
        OnlyRetainedBinders r f fuel (.port (producer.before.nextId+b.toNat) 0,ctx))
      (rest : Tree r f q (.port (lam.before.nextId+3) 0)) : Tree r f q e

/-- Complete finite checking follows from this old-only class and the
entry state. Pending function children need no restoration. Only argument
continuations return to the ready invariant, following real macro layers. -/
theorem Tree.checked (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (request : labelKey r f.negativeId .dupNeg = q)
    (tree : Tree r f q e) (tracked : Tracked f q frames ctx)
    (head : ∃ b tail, ctx q = b::tail)
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term) :
    Check r f fuel frames (e,ctx) := by
  induction tree generalizing fuel frames ctx term with
  | leaf ordinary => exact ordinary_checked edge act wf request ordinary tracked hit
  | app producer build functions rest ih =>
    obtain ⟨b,tail,top⟩ := head
    have progress := build frames ctx b tail top tracked
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,progress.pop] at hit
      simp only [Check,progress.pop]
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        simp only [NativeBalancedFanRead.decode.eq_2,progress.application] at hit
        obtain ⟨fnValue,fnHit,argRest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨argValue,argHit,_⟩ := Option.map_eq_some_iff.mp argRest
        simp only [Check,progress.application]
        refine ⟨check_of_only_retained edge act wf
          (application_function_route edge act wf progress.application) fnHit (functions b fuel _),?_⟩
        cases fuel with
        | zero => contradiction
        | succ fuel =>
          simp only [NativeBalancedFanRead.decode.eq_2,progress.returnPush] at argHit
          simp only [Check,progress.returnPush]
          exact ih progress.ready ⟨b,tail,top⟩ argHit
  | appLam producer lam build retained functions rest ih =>
    obtain ⟨b,tail,top⟩ := head
    have progress := build frames ctx b tail top tracked
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,progress.pop] at hit
      simp only [Check,progress.pop]
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        simp only [NativeBalancedFanRead.decode.eq_2,progress.application] at hit
        obtain ⟨fnValue,fnHit,argRest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨argValue,argHit,_⟩ := Option.map_eq_some_iff.mp argRest
        simp only [Check,progress.application]
        refine ⟨check_of_only_retained edge act wf
          (application_function_route edge act wf progress.application) fnHit (functions b fuel _),?_⟩
        cases fuel with
        | zero => contradiction
        | succ fuel =>
          simp only [NativeBalancedFanRead.decode.eq_2,progress.abstraction] at argHit
          obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp argHit
          simp only [Check,progress.abstraction,if_neg (retained b)]
          cases fuel with
          | zero => contradiction
          | succ fuel =>
            simp only [NativeBalancedFanRead.decode.eq_2,progress.returnPush] at bodyHit
            simp only [Check,progress.returnPush]
            exact ih progress.ready ⟨b,tail,top⟩ bodyHit

/-- At the actual old/new body frontier the real request push establishes
both entry conditions. Existing dynamic alignment supplies the target read;
no copied-leaf head, Check, Marked word or new path is a premise. -/
theorem body_forward (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (b : Bool)
    (tree : Tree r f (labelKey r f.negativeId .dupNeg) (.port f.positiveId 2))
    (hit : rawRead r.net (labelKey r) fuel (f.positiveId::frames.map Prod.fst)
      (push (labelKey r f.negativeId .dupNeg) b ctx) (.port f.positiveId 2) = some term) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel
      ((f.before.nextId+b.toNat)::frames.map Prod.snd)
      (push (labelKey r f.negativeId .dupNeg) b ctx) (.port (f.before.nextId+3) 0) = some term := by
  have checked := tree.checked edge act (reference_compiled_wellFormed closed pre) rfl
    (Tracked.copied_cons f (labelKey r f.negativeId .dupNeg) frames b ctx)
    ⟨b,ctx (labelKey r f.negativeId .dupNeg),by simp [push]⟩ hit
  exact NativeLamDynamicRead.forward_checked closed pre edge act
    (Valid.cons (.copied b) valid) (NativeLamChainPorts.route_old_body f) hit checked

end S8S10.PortOrigin.NativeLamRestoringTree
