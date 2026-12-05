import S8S10.NativeNormalSyntaxPrefix
import S8S10.NativeKeyedOldSyntaxCopyRegression

namespace S8S10.PortOrigin.NativeNormalSyntaxPrefix.Regression
open Compiler (SyntaxAt)
open NativeKeyedCopiedOperand.Regression
open NativeKeyedBodyStackHistoryRegression (beta_prefix beta_only operand_read)
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)

private theorem body_at (reg : FanNativeWires.Regular g) (tree : SyntaxAt g env e (.lam t))
    (wire : g.HasWire e (.port i 0)) : SyntaxAt g (i::env) (.port i 2) t := by
  cases tree with
  | lam tag link body =>
    have eq := unique_mate reg.unique wire link
    cases eq
    exact body

private theorem children_at (reg : FanNativeWires.Regular g) (tree : SyntaxAt g env e (.app f a))
    (wire : g.HasWire e (.port i 2)) :
    SyntaxAt g env (.port i 0) f ∧ SyntaxAt g env (.port i 1) a := by
  cases tree with
  | app tag link fn arg =>
    have eq := unique_mate reg.unique wire link
    cases eq
    exact ⟨fn,arg⟩
  | lapp tag link fn arg => cases unique_mate reg.unique wire link

/-- Extract the source-original body from the initial *whole* compiler
certificate. Physical IDs are fixed by the actual compiler's wires. -/
theorem initial_body : SyntaxAt r0.net [9,7,1] (.port 9 2) (.app (.var 0) (.var 0)) := by
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed (fun _ => true) source closed)
  have root := Compiler.compileRoot_syntax (fun _ => true) source closed
  have outer := body_at reg root (i := 1) (by unfold Net.HasWire; decide +kernel)
  have arg := (children_at reg outer (i := 2) (by unfold Net.HasWire; decide +kernel)).2
  have inside := body_at reg arg (i := 7) (by unfold Net.HasWire; decide +kernel)
  have fn := (children_at reg inside (i := 8) (by unfold Net.HasWire; decide +kernel)).1
  exact body_at reg fn (i := 9) (by unfold Net.HasWire; decide +kernel)

/-- The original lexical environment also survives the actual outer
beta. No pre-copy local-read or local-syntax assumption is supplied. -/
theorem precopy_actual : SyntaxAt r1.net [9,7,1] (.port 9 2) (.app (.var 0) (.var 0)) :=
  (compiled_body closed beta_prefix (by decide +kernel) initial_body rfl (by
    intro f mem
    have eq : f = f0 := List.mem_singleton.mp mem
    subst f
    exact ⟨rfl,by decide⟩)).2

/-- Drop only the unqueried old z frame before copying. This source
scoping fact lets the real new z owner replace it after the copy. -/
theorem precopy_body : SyntaxAt r1.net [9,1] (.port 9 2) (.app (.var 0) (.var 0)) :=
  drop_unused (pre := [9]) (extra := [7]) (tail := [1]) precopy_actual (by simp [Term.Scoped])

/-- Both actual copied environments are obtained by fresh-frame insertion;
this is the lexical environment reached by the real keyed root path. -/
theorem actual_body (b : Bool) : SyntaxAt r2.net [9,12+b.toNat,1]
    (.port 9 2) (.app (.var 0) (.var 0)) :=
  NativeSyntaxFreshFrames.fire_with_copy_frame (pre := [9]) (tail := [1])
    wf1 fire1 ⟨rfl,rfl⟩ precopy_body (by decide) (by decide) (by decide) b

theorem actual_lexical (b : Bool) :
    Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2)) [] (fun _ => []) (.pin 0)
      [9,12+b.toNat,1] (branch b) (.port 9 2) ∧
    SyntaxAt r2.net [9,12+b.toNat,1] (.port 9 2) (.app (.var 0) (.var 0)) :=
  ⟨NativeKeyedOldSyntaxCopy.Regression.actual_body_path b,actual_body b⟩

/-- For every actual body path and every fuel, compatibility now has no
pre-copy or post-copy local syntax premise. The old operand really is
unreadable at empty stack (the preserved diagnostic proves this). -/
theorem compiled_body_compatible (b : Bool) (fuel : Nat)
    (path : Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      env (branch b) (.port 9 2) finalEnv finalCtx target) :
    NativeKeyedBetaBody.Compatible (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      (fuel+2) (branch b) finalCtx (.port 8 1) :=
  NativeKeyedOldSyntaxCopy.compiled_beta_body_compatible closed beta_prefix beta_only fire1
    ⟨rfl,rfl⟩ actual_keys.1 NativeKeyedOldSyntaxCopy.Regression.before_copy_beta
    (by unfold Net.HasWire; decide +kernel) (by unfold Net.HasWire; decide +kernel)
    precopy_body (by decide) (operand_read b fuel) path

/-- The same real compiler prefix illustrates why unrestricted SyntaxAt
transport is false: substitution into a shared use leaves a negative fan
before a lambda. Ordinary reading succeeds, but SyntaxAt cannot encode
that transparent non-variable syntax edge. -/
theorem initial_substituted_use : SyntaxAt r0.net [3,1] (.port 5 1) (.var 0) := by
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed (fun _ => true) source closed)
  have root := Compiler.compileRoot_syntax (fun _ => true) source closed
  have outer := body_at reg root (i := 1) (by unfold Net.HasWire; decide +kernel)
  have fn := (children_at reg outer (i := 2) (by unfold Net.HasWire; decide +kernel)).1
  have body := body_at reg fn (i := 3) (by unfold Net.HasWire; decide +kernel)
  have inner := (children_at reg body (i := 4) (by unfold Net.HasWire; decide +kernel)).1
  exact (children_at reg inner (i := 5) (by unfold Net.HasWire; decide +kernel)).2

theorem substituted_use_read : Readback.readAt r1.net 20 [1] (.port 5 1) = some argument := by
  decide +kernel

theorem no_substituted_use_syntax (env : List Nat) (t : Term) :
    ¬ SyntaxAt r1.net env (.port 5 1) t := by
  have reg := FanNativeWires.Regular.of_wellFormed wf1
  have leg : r1.net.HasWire (.port 5 1) (.port 6 1) := by unfold Net.HasWire; decide +kernel
  have fan : (6,Tag.dupNeg) ∈ r1.net.nodes := by decide +kernel
  have root : r1.net.HasWire (.port 6 0) (.port 7 0) := by unfold Net.HasWire; decide +kernel
  intro tree
  cases tree with
  | var nd lookup tag path =>
    cases path with
    | direct wire =>
      have eq := unique_mate reg.unique leg wire
      cases eq
      cases reg.tag_eq fan tag
    | via wire aux node rest =>
      have eq := unique_mate reg.unique leg wire
      cases eq
      exact NativeKeyedOldSyntaxCopy.binder_not_principal reg rest root
  | lam tag wire body => cases unique_mate reg.unique leg wire
  | app tag wire fn arg => cases unique_mate reg.unique leg wire
  | lapp tag wire fn arg => cases unique_mate reg.unique leg wire

end S8S10.PortOrigin.NativeNormalSyntaxPrefix.Regression
