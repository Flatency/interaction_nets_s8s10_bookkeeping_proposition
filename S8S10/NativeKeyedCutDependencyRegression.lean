import S8S10.NativeKeyedDependencyAncestry
import S8S10.NativeKeyedBodyStackHistoryRegression
import S8S10.NativeKeyedSyntaxFrontierRegression
import S8S10.SourceTableSemanticsCore

namespace S8S10.PortOrigin.NativeKeyedCutDependency.Regression
open NativeKeyedCopiedOperand.Regression
open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (labelKey)
open NativeKeyedBodyHeads (Descends)

private abbrev mv := rawMove r2.net (labelKey r2)

/-- Two real root visits to the same physical operand choose different
copied owners. The path includes the actual positive-front pop. -/
theorem dependency (b : Bool) : Needs mv (12+b.toNat) 2 (branch b) (.port 8 1) := by
  cases b <;> exact .follow rfl (.binder rfl)

/-- The compiler-derived producer barrier preserves just this dependency
at EVERY actual body descendant, not only the two preselected cut leaves.
The operand need not have an ordinary/empty-stack reading. -/
theorem every_body_cursor (b : Bool)
    (path : Descends mv env (branch b) (.port 9 2) finalEnv finalCtx target) :
    Needs mv (12+b.toNat) 2 finalCtx (.port 8 1) :=
  (dependency b).transfer (NativeKeyedBodyStackHistoryRegression.all_body_compatible b 0 path)

/-- Consequently any successful operand reading at such a cut must use
the actually selected copied owner. No post-beta read is supplied. -/
theorem required_owner (b : Bool)
    (path : Descends mv env (branch b) (.port 9 2) finalEnv finalCtx target)
    (old : rawRead r2.net (labelKey r2) fuel Γ finalCtx (.port 8 1) = some t) :
    12+b.toNat ∈ Γ := (every_body_cursor b path).mem old

/-- A dependency of the copied lambda's BODY crosses its negative push
and matching positive pop. No ordinary Tree is supplied to its derivation. -/
theorem copied_body_path (b : Bool) :
    Descends mv [12+b.toNat,1] (fun _ => []) (.port (12+b.toNat) 2)
      [12+b.toNat,1] (fun _ => []) (.port 14 (if b then 2 else 1)) := by
  have restored (bit : Bool) : NativeBalancedFanRead.setStack (branch bit) (some originKey) [] =
      (fun _ => []) := by
    funext name
    simp [NativeBalancedFanRead.setStack,branch,FanContext.push]
  have pop (bit : Bool) : mv (.port 8 1) (branch bit) =
      (.follow (.port 14 (if bit then 2 else 1)),fun _ => []) := by
    cases bit
    · exact Prod.ext rfl (restored false)
    · exact Prod.ext rfl (restored true)
  cases b
  · exact .follow rfl (.arg rfl (.follow (pop false) .here))
  · exact .follow rfl (.arg rfl (.follow (pop true) .here))

theorem copied_body_dependency (b : Bool) :
    ∃ fuel, Needs mv (12+b.toNat) fuel (fun _ => []) (.port (12+b.toNat) 2) := by
  apply (path_dependencies (copied_body_path b) ?_ ?_ (.head _)).1
  · cases b <;> rfl
  · cases b <;> decide

/-- The selected u path is inferred directly from its strict cut lookup,
not from an ordinary body certificate or a hand-supplied dependency. -/
theorem selected_cut_dependency (b c : Bool) :
    ∃ fuel, Needs mv 9 fuel (branch b) (.port 9 2) := by
  apply (cut_dependencies (locals := []) (cut_path b c) ?_).1
  cases b <;> cases c <;> decide +kernel

/-- Replacing actual context transfer by a physical-address-only claim is
false on this compiled reachable graph, for EVERY proposed path budget. -/
theorem opposite_branch (fuel : Nat) : ¬ Needs mv 12 fuel (branch true) (.port 8 1) := by
  intro need
  have impossible : 12 ∈ ([13,1] : List Nat) := need.mem (operand_at_actual_stack true)
  simp at impossible

theorem no_uniform_dependency : ¬ (∀ ctx, Needs mv 12 2 ctx (.port 8 1)) := by
  intro all
  exact opposite_branch 2 (all (branch true))

/-- The old ordinary Needs cannot encode even the valid false-branch
dependency: its membership lemma would also apply at the true branch. -/
theorem no_ordinary_dependency :
    ¬ NativeOrdinaryCutDemand.Needs r2.net 12 (.port 8 1) := by
  intro need
  have impossible : 12 ∈ ([13,1] : List Nat) := need.mem (operand_at_actual_stack true)
  simp at impossible

/-- This is genuinely outside ordinary-root readability at every fuel.
An ordinary root would supply a local semantic Tree and hence an empty-stack
operand read, contradicting the actual installed copied front. -/
theorem ordinary_root_impossible (fuel : Nat) :
    DemandTransparentRead.readAt r2.net fuel [] (.pin 0) = none := by
  cases result : DemandTransparentRead.readAt r2.net fuel [] (.pin 0) with
  | none => rfl
  | some t =>
    obtain ⟨u,tree⟩ := NativeOrdinaryLexicalAncestry.at_descendant result (operand_path false)
    obtain ⟨k,read⟩ := tree.keyed (labelKey r2)
    have impossible := read (fun _ => [])
    rw [operand_empty_impossible] at impossible
    contradiction

/-- The observations used in the obstruction are two real descendants of
the same successful old keyed ROOT, not artificially changed environments. -/
theorem actual_boundary :
    rawRead r2.net (labelKey r2) 30 [] (fun _ => []) (.pin 0) = some afterOuter ∧
    (∀ fuel, DemandTransparentRead.readAt r2.net fuel [] (.pin 0) = none) ∧
    Needs mv 12 2 (branch false) (.port 8 1) ∧
    (∀ fuel, ¬ Needs mv 12 fuel (branch true) (.port 8 1)) :=
  ⟨old_root,ordinary_root_impossible,dependency false,opposite_branch⟩

/-- Both actual prefix steps have no report choice; public admission is
therefore independent of the Reader parameter. No fan-pairing claim. -/
theorem public_prefix (R : SourceTableSemantics.Reader) :
    Schedule.Trace (SourceTableSemantics.Fires R source) [f0,f1] r0 r2 := by
  apply Schedule.Trace.cons (SourceTableSemantics.of_justified fire0 ?_)
  · apply Schedule.Trace.cons (SourceTableSemantics.of_justified fire1 ?_) .nil
    intro bit eq; cases eq
  · intro bit eq; cases eq

/-- The obstruction is NOT to beta semantics. Reuse the existing actual
compiler-derived frontier (not the old computed supported/Core fixture)
and the real installation theorem to construct two source beta steps. -/
theorem existing_development : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedUseFrontier.root_develop wf2 fire2 rfl nonidentity old_root
    NativeKeyedSyntaxFrontier.Regression.compiled_residual
  rw [show f2.negativeId = 8 from rfl,logical_count] at result
  exact result

end S8S10.PortOrigin.NativeKeyedCutDependency.Regression
