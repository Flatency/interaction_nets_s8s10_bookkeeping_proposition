import S8S10.NativeSemanticLastWrite
import S8S10.NativeNormalSyntaxPrefixRegression

namespace S8S10.PortOrigin.NativeSemanticLexical.Regression
open NativeKeyedCopiedOperand.Regression
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)

private theorem body_at (reg : FanNativeWires.Regular g) (tree : Compiler.SyntaxAt g env e (.lam t))
    (wire : g.HasWire e (.port i 0)) : Compiler.SyntaxAt g (i::env) (.port i 2) t := by
  cases tree with
  | lam tag link body =>
    have eq := unique_mate reg.unique wire link
    cases eq
    exact body

/-- Source-original operand, extracted from the whole actual compiler tree. -/
theorem initial_argument : Compiler.SyntaxAt r0.net [1] (.port 2 1) argument := by
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed (fun _ => true) source closed)
  have root := Compiler.compileRoot_syntax (fun _ => true) source closed
  have outer := body_at reg root (i := 1) (by unfold Net.HasWire; decide +kernel)
  have wire : r0.net.HasWire (.port 1 2) (.port 2 2) := by unfold Net.HasWire; decide +kernel
  cases outer with
  | app tag link fn arg =>
    have eq := unique_mate reg.unique wire link
    cases eq
    exact arg
  | lapp tag link fn arg => cases unique_mate reg.unique wire link

/-- Precisely the old operand's physical region. The beta patch replaces
its incoming APP socket by the old negative fan's principal; all internal
syntax and binding ports are retained. No readback fact occurs here. -/
private def Region (a b : Endpoint) : Prop := (a,b) ∈
  [(.port 2 1,.port 6 0),(.port 7 2,.port 7 2),(.port 8 0,.port 8 0),
   (.port 8 1,.port 8 1),(.port 9 2,.port 9 2),(.port 10 0,.port 10 0),
   (.port 10 1,.port 10 1),(.port 11 0,.port 11 0)]

private theorem installed_layers (a b) (related : Region a b) :
    Layer Region (DemandTransparentRead.view r0.net a) (DemandTransparentRead.view r1.net b) := by
  simp only [Region,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at related
  rcases related with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change Layer Region (.abstraction 7) (.abstraction 7)
    exact .lam (by simp [Region])
  · change Layer Region (.application (.port 8 0) (.port 8 1)) (.application (.port 8 0) (.port 8 1))
    exact .app (by simp [Region]) (by simp [Region])
  · change Layer Region (.abstraction 9) (.abstraction 9)
    exact .lam (by simp [Region])
  · change Layer Region (.binder 7) (.binder 7)
    exact .binder
  · change Layer Region (.application (.port 10 0) (.port 10 1)) (.application (.port 10 0) (.port 10 1))
    exact .app (by simp [Region]) (by simp [Region])
  · change Layer Region (.follow (.port 11 0)) (.follow (.port 11 0))
    exact .follow (by simp [Region])
  · change Layer Region (.follow (.port 11 0)) (.follow (.port 11 0))
    exact .follow (by simp [Region])
  · change Layer Region (.binder 9) (.binder 9)
    exact .binder

/-- The selected old variable certificate, before real outer beta. -/
theorem before_substitution : Tree r0.net [3,1] (.port 5 1) (.var 0) :=
  of_syntax (.of_wellFormed (compileRoot_wellFormed _ _ closed))
    NativeNormalSyntaxPrefix.Regression.initial_substituted_use

/-- Derive the entire new semantic certificate from the OLD compiler
operand and actual installed layers. The newly inserted transparent fan
is retained, not silently treated as a direct compiler syntax edge. -/
theorem after_substitution : Tree r1.net [1] (.port 5 1) argument := by
  have old := of_syntax (.of_wellFormed (compileRoot_wellFormed _ _ closed)) initial_argument
  have moved := transport old installed_layers (show Region (.port 2 1) (.port 6 0) from by simp [Region])
  exact .follow rfl moved

/-- This is an actual RefFire substitution, not an arbitrary graph pair. -/
theorem actual_substitution : RefFire NativeAnnLastWitness.oracle r0 f0 r1 ∧
    Tree r0.net [3,1] (.port 5 1) (.var 0) ∧
    Tree r1.net [1] (.port 5 1) ((Term.var 0).instantiate argument) :=
  ⟨fire0,before_substitution,after_substitution⟩

/-- Strict indexed reading is derived, at a uniform budget for every
arriving stack, from the transported source certificate. -/
theorem after_keyed : ∃ fuel, ∀ ctx, NativeBalancedFanRead.rawRead r1.net
    (NativeRetainedFanNames.labelKey r1) fuel [1] ctx (.port 5 1) = some argument :=
  after_substitution.keyed _

/-- Strict extension of SyntaxAt on the already established real test. -/
theorem separates_syntax : Tree r1.net [1] (.port 5 1) argument ∧
    ∀ env t, ¬ Compiler.SyntaxAt r1.net env (.port 5 1) t :=
  ⟨after_substitution,NativeNormalSyntaxPrefix.Regression.no_substituted_use_syntax⟩

/-- The negative fan is crossed BEFORE lambda z. The final variable
corridor itself is the direct 8.1--7.1 wire, with no negative write. -/
theorem path_before_binder :
    Descends (rawMove r1.net (NativeRetainedFanNames.labelKey r1)) [1] (fun _ => []) (.port 5 1)
      [7,1] (branch false) (.port 8 1) := by
  apply Descends.follow (f := .port 6 0) (next := branch false)
  · rfl
  apply Descends.lam (n := 7) (next := branch false)
  · rfl
  apply Descends.arg (f := .port 8 0) (next := branch false)
  · rfl
  exact .here

theorem terminal_direct : r1.net.HasWire (.port 8 1) (.port 7 1) := by
  unfold Net.HasWire; decide +kernel

theorem terminal_binder :
    (rawMove r1.net (NativeRetainedFanNames.labelKey r1) (.port 8 1) (branch false)).1 = .binder 7 := rfl

/-- A terminal-corridor-only 'no write' conclusion would be wrong here:
the actual observed head is the earlier seam's bit. -/
theorem earlier_write_matters :
    ((branch false) (some originKey)).head? = some false ∧
    ((branch false) (some originKey)).head? ≠ ([] : List Bool).head? := by
  simp [branch,FanContext.push]

/-- General whole-path theorem instantiated on the real seam. -/
theorem actual_last_write :
    ∃ es, NativeKeyedStackEffects.PathEdits r1.net (NativeRetainedFanNames.labelKey r1)
      (some originKey) (fun _ => []) (.port 5 1) (branch false) (.port 8 1) es ∧
      (∀ b, NativeKeyedStackEffects.Edit.pop b ∉ es) ∧
      NativeSemanticLastWrite.lastWrite es = some false := by
  obtain ⟨_,es,path,free,head⟩ := NativeSemanticLastWrite.head_at_binder
    after_substitution path_before_binder terminal_binder (some originKey)
  refine ⟨es,path,free,?_⟩
  simpa only [earlier_write_matters.1,List.head?_nil,Option.or_none] using head.symm

end S8S10.PortOrigin.NativeSemanticLexical.Regression
