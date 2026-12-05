import S8S10.NativeLamRestoringTree
import S8S10.NativeLamMarkerKeyProduction
import S8S10.NativeLamMarkerWitness

/-! The real front=true source fixture is an instance of the producer tree.
Both APP function branches terminate at retained binders while the request
bit is pending. Only the argument branches return it through the producer
rectangles. No marked-word leaf check or earlier root transfer is used. -/
namespace S8S10.PortOrigin.NativeLamPendingTreeWitness

open NativeLamBalancedFrontWitness
open NativeLamMarkerWitness (f5 s6 fire5 copy_action)
open NativeLamProducerPending
open NativeLamRestoringTree (Tree)
open NativeLamLatestCopiedFrame (Tracked)
open NativeLamFramePositions (Frames)
open NativeLamRetainedBinderRead (OnlyRetainedBinders)
open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeLamDynamicFrames (Valid)
open FanContext (Context push)

private theorem pre2 : Schedule.Steps (RefStep oracle) 2 (refInit (fun _ => true) source) s2 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ .nil)

private theorem pre4 : Schedule.Steps (RefStep oracle) 4 (refInit (fun _ => true) source) s4 :=
  pre2.snoc ⟨f2,fire2⟩ |>.snoc ⟨f3,fire3⟩

/-- Name the live target request from its actual birth/survival chain. -/
theorem request_name : labelKey s5 f5.negativeId .dupNeg = some requestKey :=
  NativeLamMarkerKeyProduction.produced_key_names.1

private theorem first_key : labelKey s4 (f2.before.nextId+3) .dupPos =
    labelKey s5 f5.negativeId .dupNeg := by
  have born := (NativeAppLamCopyKeys.front_keys_of_steps closed pre2 fire2 rfl fire3 rfl rfl).1
  exact born.trans (NativeLamMarkerKeyProduction.lam1_keys.1.trans
    NativeLamMarkerKeyProduction.produced_keys.1.symm)

private theorem second_key : labelKey s4 f4.positiveId .dupPos =
    labelKey s5 f5.negativeId .dupNeg :=
  NativeLamMarkerKeyProduction.lam3_keys.1.trans
    (NativeLamMarkerKeyProduction.app2_keys.1.trans
      (NativeLamMarkerKeyProduction.lam1_keys.1.trans
        NativeLamMarkerKeyProduction.produced_keys.1.symm))

/-- The first block is born at f2/f3 and all four inspected owners survive
f4. Its pending bit follows physical APP b and lambda b, then is returned. -/
theorem first_progress (frames : Frames) (ctx : Context Key) (b : Bool) (tail : List Bool)
    (top : ctx (labelKey s5 f5.negativeId .dupNeg) = b::tail)
    (tracked : Tracked f5 (labelKey s5 f5.negativeId .dupNeg) frames ctx) :
    AppLamProgress move f5 (labelKey s5 f5.negativeId .dupNeg) frames
      f2 f3 b tail (.port 6 2) ctx := by
  have result := app_lam_progress_after_trace (target := f5) closed pre2
    fire2 rfl fire3 rfl rfl (.cons fire4 .nil)
    (e := .port 6 2) (by unfold Net.HasWire; decide +kernel)
    (b := b) (tail := tail)
    (by
      intro frame member
      obtain rfl := List.mem_singleton.mp member
      constructor
      · unfold Endpoint.away; decide +kernel
      · intro n inside
        change n ∈ [14+b.toNat,17,18+b.toNat,21] at inside
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl <;> cases b <;> decide +kernel)
    ctx (by simpa only [first_key] using top) (by simpa only [first_key] using tracked)
    (new_lambda_ne_resident fire2 rfl fire3 rfl
      (reference_compiled_wellFormed closed pre2) (owner := f5.positiveId)
      (tag := .lam) (by decide +kernel) b)
  simpa only [first_key] using result

/-- The second block is the actual f4 APP producer, including its real
inherited key, not a postulated matching negative-fan head. -/
theorem second_progress (frames : Frames) (ctx : Context Key) (b : Bool) (tail : List Bool)
    (top : ctx (labelKey s5 f5.negativeId .dupNeg) = b::tail)
    (tracked : Tracked f5 (labelKey s5 f5.negativeId .dupNeg) frames ctx) :
    AppProgress move f5 (labelKey s5 f5.negativeId .dupNeg) frames
      f4 b tail (.port 21 0) ctx := by
  have result := app_progress (target := f5) closed pre4 fire4 rfl
    (PassiveReadNormal.mate_wire principal_mates.1) ctx
    (by simpa only [second_key] using top) (by simpa only [second_key] using tracked)
  simpa only [second_key] using result

/-- The actual function branches terminate without returning the pending
bit: their binders are the retained lexical owners, not the copied owner 6. -/
theorem function_layers (b : Bool) (ctx : Context Key) :
    move (.port (14+b.toNat) 0) ctx = (.binder (10+b.toNat),ctx) ∧
    move (.port (22+b.toNat) 0) ctx = (.binder (18+b.toNat),ctx) := by
  cases b <;> exact ⟨rfl,rfl⟩

private theorem first_functions (b : Bool) (fuel : Nat) (ctx : Context Key) :
    OnlyRetainedBinders s5 f5 fuel (.port (f2.before.nextId+b.toNat) 0,ctx) := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
    change (match move (.port (14+b.toNat) 0) ctx with
      | (.binder owner,_) => owner ≠ f5.positiveId
      | (.abstraction owner,next) => OnlyRetainedBinders s5 f5 fuel (.port owner 2,next)
      | (.application fn arg,next) => OnlyRetainedBinders s5 f5 fuel (fn,next) ∧
          OnlyRetainedBinders s5 f5 fuel (arg,next)
      | (.follow out,next) => OnlyRetainedBinders s5 f5 fuel (out,next)
      | (.stuck,_) => True)
    rw [(function_layers b ctx).1]
    change 10+b.toNat ≠ 6
    cases b <;> decide

private theorem second_functions (b : Bool) (fuel : Nat) (ctx : Context Key) :
    OnlyRetainedBinders s5 f5 fuel (.port (f4.before.nextId+b.toNat) 0,ctx) := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
    change (match move (.port (22+b.toNat) 0) ctx with
      | (.binder owner,_) => owner ≠ f5.positiveId
      | (.abstraction owner,next) => OnlyRetainedBinders s5 f5 fuel (.port owner 2,next)
      | (.application fn arg,next) => OnlyRetainedBinders s5 f5 fuel (fn,next) ∧
          OnlyRetainedBinders s5 f5 fuel (arg,next)
      | (.follow out,next) => OnlyRetainedBinders s5 f5 fuel (out,next)
      | (.stuck,_) => True)
    rw [(function_layers b ctx).2]
    change 18+b.toNat ≠ 6
    cases b <;> decide

/-- A complete finite structural producer tree, valid for arbitrary initial
stacks and either selected branch. Its only copied-binder leaf is ordinary. -/
theorem body_tree : Tree s5 f5 (labelKey s5 f5.negativeId .dupNeg) (.port 6 2) := by
  refine .appLam f2 f3 first_progress ?_ first_functions ?_
  · intro b
    exact new_lambda_ne_resident fire2 rfl fire3 rfl
      (reference_compiled_wellFormed closed pre2) (owner := f5.positiveId)
      (tag := .lam) (by decide +kernel) b
  · exact .app f4 second_progress second_functions
      (.leaf (.outer (PassiveReadNormal.mate_wire principal_mates.2)))

private theorem outer_frames_valid (b : Bool) :
    Valid s5 f5 [(10+b.toNat,10+b.toNat)] := by
  apply Valid.cons (.kept (tag := .lam) ?_ ?_ ?_) Valid.nil
  all_goals cases b <;> decide +kernel

/-- Every successful old body read transfers through the new structural
producer proof. No old leaf Check, marked word, or target read is supplied. -/
theorem body_forward (b : Bool) (ctx : Context Key)
    (hit : rawRead s5.net (labelKey s5) fuel [6,10+b.toNat]
      (push (some requestKey) b ctx) (.port 6 2) = some term) :
    ∃ newFuel, rawRead s6.net (labelKey s6) newFuel [26+b.toNat,10+b.toNat]
      (push (some requestKey) b ctx) (.port 29 0) = some term := by
  have result := NativeLamRestoringTree.body_forward closed pre5 fire5 copy_action
    (outer_frames_valid b) b body_tree (by simpa only [request_name] using hit)
  simpa only [request_name] using result

/-- Executing the old public body reader gives the concrete shared term. -/
theorem old_body_read (b : Bool) (ctx : Context Key) :
    rawRead s5.net (labelKey s5) 8 [6,10+b.toNat]
      (push (some requestKey) b ctx) (.port 6 2) =
        some (.app (.var 1) (.lam (.app (.var 0) (.var 1)))) := by
  cases b <;> rfl

/-- The actual target body success is obtained from body_forward, rather
than by recomputing or supplying its result. -/
theorem transferred_body (b : Bool) (ctx : Context Key) :
    ∃ newFuel, rawRead s6.net (labelKey s6) newFuel [26+b.toNat,10+b.toNat]
      (push (some requestKey) b ctx) (.port 29 0) =
        some (.app (.var 1) (.lam (.app (.var 0) (.var 1)))) :=
  body_forward b ctx (old_body_read b ctx)

/-- The same structural tree checks each actual old root branch. Its newest
copied frame is introduced by the real request push, not by a leaf test. -/
theorem body_checked (b : Bool) (ctx : Context Key) :
    NativeLamDynamicCheck.Check s5 f5 8
      [(6,26+b.toNat),(10+b.toNat,10+b.toNat)]
      (.port 6 2,push (some requestKey) b ctx) := by
  have checked := body_tree.checked fire5 copy_action
    (reference_compiled_wellFormed closed pre5) rfl
    (Tracked.copied_cons f5 (labelKey s5 f5.negativeId .dupNeg)
      [(10+b.toNat,10+b.toNat)] b ctx)
    ⟨b,ctx (labelKey s5 f5.negativeId .dupNeg),by simp [push]⟩
    (by simpa only [request_name] using old_body_read b ctx)
  simpa only [request_name] using checked

/-- Rebuild the complete old root check from the two new structural body
proofs. No earlier root or marked copied-leaf check is referenced. -/
theorem root_checked (ctx : Context Key) :
    NativeLamDynamicCheck.Check s5 f5 13 [] (.pin 0,ctx) := by
  change NativeLamDynamicCheck.Check s5 f5 8 [(6,26),(10,10)]
      (.port 6 2,push (some requestKey) false ctx) ∧
    NativeLamDynamicCheck.Check s5 f5 8 [(6,27),(11,11)]
      (.port 6 2,push (some requestKey) true ctx)
  exact ⟨body_checked false ctx,body_checked true ctx⟩

/-- Complete new root readability now follows from the producer Tree proof.
The old public root execution is the only successful root read used. -/
theorem root_transferred (ctx : Context Key) :
    ∃ fuel, rawRead s6.net (labelKey s6) fuel [] ctx (.pin 0) =
      some (.app operand operand) :=
  NativeLamDynamicRead.boundary_forward closed pre5 fire5 copy_action
    (root_read ctx) (root_checked ctx)

end S8S10.PortOrigin.NativeLamPendingTreeWitness
