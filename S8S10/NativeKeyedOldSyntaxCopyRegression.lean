import S8S10.NativeSyntaxFreshFrames
import S8S10.NativeKeyedBodyStackHistoryRegression

namespace S8S10.PortOrigin.NativeKeyedOldSyntaxCopy.Regression
open NativeKeyedCopiedOperand.Regression
open NativeKeyedBodyStackHistoryRegression (beta_prefix beta_only operand_read physical_barrier)
open NativeBalancedFanRead (rawMove rawRead)
open NativeKeyedBodyHeads (Descends)

/-- The actual old local emission uses APP 10 and the compiler's binder
layout at 11. Invoke emit_syntax and bindTree_read_path rather than
assembling either a keyed read tree or a post-copy syntax tree. -/
theorem old_body_syntax : Compiler.SyntaxAt r1.net [9,1] (.port 9 2)
    (.app (.var 0) (.var 0)) := by
  let start : Compiler.Builder := ⟨10,[],[]⟩
  let emitted : Compiler.Builder := ⟨11,[(10,.app)],[(.port 9 2,.port 10 2)]⟩
  have routes {e} (mem : e ∈ [Endpoint.port 10 0,.port 10 1]) :
      Compiler.BinderReadPath r1.net e (.port 9 1) :=
    Compiler.bindTree_read_path emitted (.port 9 1) [.port 10 0,.port 10 1]
      (by decide +kernel) (by decide +kernel) mem
  apply Compiler.emit_syntax (.app (.var 0) (.var 0)) (fun _ => true)
    [.body,.arg,.body,.fn,.body] (.port 9 2) start r1.net [9,1] (by decide) (by decide)
  · constructor <;> decide +kernel
  · intro idx sink used
    change (idx,sink) ∈ [(0,Endpoint.port 10 0),(0,Endpoint.port 10 1)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
    rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨9,rfl,by decide +kernel,routes (by simp)⟩
    · exact ⟨9,rfl,by decide +kernel,routes (by simp)⟩

/-- This post-copy certificate is now a theorem of actual installation. -/
theorem derived_body_syntax : Compiler.SyntaxAt r2.net [9,1] (.port 9 2)
    (.app (.var 0) (.var 0)) :=
  fire_syntax wf1 fire1 ⟨rfl,rfl⟩ old_body_syntax (by decide) (by decide)

theorem derived_all_paths
    (path : Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      env ctx (.port 9 2) finalEnv finalCtx target) :
    NativeKeyedStackEffects.PathEdits r2.net (NativeRetainedFanNames.labelKey r2)
      (some originKey) ctx (.port 9 2) finalCtx target [] :=
  NativeKeyedSyntaxStack.path_silent (.of_wellFormed wf2) physical_barrier
    (.inl ⟨_,_,derived_body_syntax⟩) path

theorem before_copy_beta : ActiveAt nativeSignature r1.net 9 8 .lam .app := by
  unfold ActiveAt Net.HasWire
  decide +kernel

/-- The source-history compatibility entry consumes only the old local
compiler certificate; all post-copy body paths are covered at once. -/
theorem derived_compatible (b : Bool) (fuel : Nat)
    (path : Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      env (branch b) (.port 9 2) finalEnv finalCtx target) :
    NativeKeyedBetaBody.Compatible (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      (fuel+2) (branch b) finalCtx (.port 8 1) :=
  compiled_beta_body_compatible closed beta_prefix beta_only fire1
    ⟨rfl,rfl⟩ actual_keys.1 before_copy_beta (by unfold Net.HasWire; decide +kernel)
    (by unfold Net.HasWire; decide +kernel) old_body_syntax
    (by decide) (operand_read b fuel) path

/-- Scope cannot be dropped unconditionally: the same real reachable
prefix has a retained variable operand whose old owner is copied. -/
theorem old_copied_owner_syntax : Compiler.SyntaxAt r1.net [7] (.port 8 1) (.var 0) :=
  .var (by decide) rfl (by decide +kernel) (.direct (by unfold Net.HasWire; decide +kernel))

/-- After copying it is keyed-readable from the actual branch context,
but it has NO ordinary compiler SyntaxAt certificate for any env/term.
This is a boundary of syntax retention, not beta unsoundness. -/
theorem no_post_operand_syntax (env : List Nat) (t : Term) :
    ¬ Compiler.SyntaxAt r2.net env (.port 8 1) t := by
  intro tree
  obtain ⟨fuel,hit⟩ := tree.read (.of_wellFormed wf2)
  have stuck : Readback.view r2.net (.port 8 1) = .stuck := rfl
  cases fuel <;> simp only [Readback.readAt,stuck] at hit <;> contradiction

/-- The certificate is now at the *actual* post-copy body environment,
not merely a separate environment witnessing the same stack shape. -/
theorem actual_body_syntax (b : Bool) : Compiler.SyntaxAt r2.net [9,12+b.toNat,1]
    (.port 9 2) (.app (.var 0) (.var 0)) := by
  exact NativeSyntaxFreshFrames.fire_with_copy_frame (pre := [9]) (tail := [1])
    wf1 fire1 ⟨rfl,rfl⟩ old_body_syntax (by decide) (by decide) (by decide) b

private theorem descend_append
    (first : Descends m env ctx e middleEnv middleCtx middle)
    (last : Descends m middleEnv middleCtx middle finalEnv finalCtx target) :
    Descends m env ctx e finalEnv finalCtx target := by
  induction first with
  | here => exact last
  | lam view path ih => exact .lam view (ih last)
  | fn view path ih => exact .fn view (ih last)
  | arg view path ih => exact .arg view (ih last)
  | follow view path ih => exact .follow view (ih last)

/-- Compose the previously checked real root occurrence with the APP
function and lambda body edges, retaining its exact Γ and producer stack. -/
theorem actual_body_path (b : Bool) :
    Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2)) [] (fun _ => []) (.pin 0)
      [9,12+b.toNat,1] (branch b) (.port 9 2) :=
  descend_append (occurrence_path b) (.fn rfl (.lam rfl .here))

/-- A directly consumable lexical/body pair for a Core theorem requiring
SyntaxAt at i::Γ along the actual successful root unfolding. -/
theorem actual_lexical_certificate (b : Bool) :
    Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2)) [] (fun _ => []) (.pin 0)
      (9 :: [12+b.toNat,1]) (branch b) (.port 9 2) ∧
    Compiler.SyntaxAt r2.net (9 :: [12+b.toNat,1]) (.port 9 2) (.app (.var 0) (.var 0)) :=
  ⟨actual_body_path b,actual_body_syntax b⟩

end S8S10.PortOrigin.NativeKeyedOldSyntaxCopy.Regression
