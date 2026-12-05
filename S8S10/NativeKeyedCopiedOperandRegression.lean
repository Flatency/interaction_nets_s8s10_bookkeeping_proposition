import S8S10.NativeKeyedCopiedOperand
import S8S10.NativeKeyedBodyHeads
import S8S10.NativeKeyedUseFrontier
import S8S10.NativeAnnLastWitness

namespace S8S10.PortOrigin.NativeKeyedCopiedOperand.Regression
open NativeAnnLastWitness (oracle advance)
open NativeBalancedFanRead (rawRead rawMove)
open NativeKeyedBodyHeads (Descends)

/-- λh.(λx.(h x) x)(λz.(λu.u u) z), all APP. The selected binder u
is retained; z is the enclosing copied binder. -/
def source : Term := .lam (.app (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))
  (.lam (.app (.lam (.app (.var 0) (.var 0))) (.var 0))))
def argument : Term := .lam (.app (.lam (.app (.var 0) (.var 0))) (.var 0))
def afterOuter : Term := .lam (.app (.app (.var 0) argument) argument)
def r0 := refInit (fun _ => true) source
def f0 := frameOf oracle r0 3 2 .lam .app
def r1 := advance r0 3 2 .lam .app
def f1 := frameOf oracle r1 7 6 .lam .dupNeg
def r2 := advance r1 7 6 .lam .dupNeg
def f2 := frameOf oracle r2 9 8 .lam .app
def r3 := advance r2 9 8 .lam .app

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
theorem fire0 : RefFire oracle r0 f0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle r1 f1 r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle r2 f2 r3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pretrace : Schedule.Trace (RefFire oracle) [f0,f1] r0 r2 :=
  .cons fire0 (.cons fire1 .nil)
theorem reachable : Schedule.Trace (RefFire oracle) [f0,f1,f2] r0 r3 :=
  pretrace.append (.cons fire2 .nil)
theorem wf1 : r1.net.WellFormed nativeSignature [.neg] :=
  reference_compiled_wellFormed closed (show Schedule.Trace (RefFire oracle) [f0] r0 r1 from .cons fire0 .nil).steps
theorem wf2 : r2.net.WellFormed nativeSignature [.neg] :=
  reference_compiled_wellFormed closed pretrace.steps

theorem selected_live : ActiveAt nativeSignature r2.net 9 8 .lam .app := by
  unfold ActiveAt Net.HasWire; decide +kernel
theorem nonidentity : ¬ r2.net.HasWire (.port 9 1) (.port 9 2) := by
  unfold Net.HasWire; decide +kernel

def originKey : LampingReadbackConstruction.ForkKey :=
  .input (.site [.body,.fn] (.fork []))
def branch (b : Bool) : FanContext.Context (Option LampingReadbackConstruction.ForkKey) :=
  FanContext.push (some originKey) b (fun _ => [])

theorem actual_keys :
    NativeRetainedFanNames.labelKey r1 6 .dupNeg = some originKey ∧
    NativeRetainedFanNames.labelKey r2 14 .dupPos = some originKey ∧
    NativeRetainedFanNames.labelKey r2 15 .dupNeg = some originKey := by decide +kernel

theorem source_beta : Term.Beta source afterOuter := .body (.contract _ _)

theorem old_root : rawRead r2.net (NativeRetainedFanNames.labelKey r2)
    30 [] (fun _ => []) (.pin 0) = some afterOuter := by decide +kernel

/-- Both real root paths enter the *same* inner APP at different actual
key stacks and different lexical z owners. No artificial inserted frame. -/
theorem occurrence_path (b : Bool) :
    Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2)) [] (fun _ => []) (.pin 0)
      [12+b.toNat,1] (branch b) (.port 15 0) := by
  cases b
  · exact .follow rfl (.lam rfl (.fn rfl (.arg rfl (.lam rfl (.follow rfl .here)))))
  · exact .follow rfl (.lam rfl (.arg rfl (.lam rfl (.follow rfl .here))))

theorem operand_path (b : Bool) :
    Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2)) [] (fun _ => []) (.pin 0)
      [12+b.toNat,1] (branch b) (.port 8 1) := by
  cases b
  · exact .follow rfl (.lam rfl (.fn rfl (.arg rfl (.lam rfl (.follow rfl (.arg rfl .here))))))
  · exact .follow rfl (.lam rfl (.arg rfl (.lam rfl (.follow rfl (.arg rfl .here)))))

theorem operand_at_actual_stack (b : Bool) :
    rawRead r2.net (NativeRetainedFanNames.labelKey r2) 2 [12+b.toNat,1]
      (branch b) (.port 8 1) = some (.var 0) := by cases b <;> decide +kernel

/-- Each selected u occurrence merely pushes its own input fork, which
is distinct from the enclosing x fork propagated to the copied z front. -/
theorem producer_separation :
    NativeRetainedFanNames.labelKey r2 11 .dupNeg ≠
      NativeRetainedFanNames.labelKey r2 14 .dupPos := by decide +kernel

theorem cut_path (b c : Bool) :
    Descends (rawMove r2.net (NativeRetainedFanNames.labelKey r2))
      [9,12+b.toNat,1] (branch b) (.port 9 2)
      [9,12+b.toNat,1]
      (FanContext.push (NativeRetainedFanNames.labelKey r2 11 .dupNeg) c (branch b)) (.port 11 0) := by
  cases c
  · exact .fn rfl (.follow rfl .here)
  · exact .arg rfl (.follow rfl .here)

theorem cut_compatible (b c : Bool) (fuel : Nat) :
    NativeKeyedBetaBody.Compatible (rawMove r2.net (NativeRetainedFanNames.labelKey r2)) fuel
      (branch b) (FanContext.push (NativeRetainedFanNames.labelKey r2 11 .dupNeg) c (branch b))
      (.port 8 1) := by
  have live : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := by
    unfold ActiveAt Net.HasWire; decide +kernel
  have use : r1.net.HasWire (.port 8 1) (.port 7 1) := by unfold Net.HasWire; decide +kernel
  exact compatible_push_other (key := NativeRetainedFanNames.labelKey r2)
    wf1 live use rfl producer_separation fuel (branch b) c

theorem operand_at_cut (b c : Bool) :
    rawRead r2.net (NativeRetainedFanNames.labelKey r2) 2 [12+b.toNat,1]
      (FanContext.push (NativeRetainedFanNames.labelKey r2 11 .dupNeg) c (branch b))
      (.port 8 1) = some (.var 0) :=
  NativeKeyedBetaBody.compatible_read (cut_compatible b c 2) (operand_at_actual_stack b)

/-- Unlike the operand, the selected lambda's body has empty-stack support. -/
theorem body_empty : rawRead r2.net (NativeRetainedFanNames.labelKey r2) 8 [9]
    (fun _ => []) (.port 9 2) = some (.app (.var 0) (.var 0)) := by decide +kernel

theorem operand_empty_impossible (fuel : Nat) (env : List Nat) :
    rawRead r2.net (NativeRetainedFanNames.labelKey r2) fuel env (fun _ => []) (.port 8 1) = none := by
  have use : r1.net.HasWire (.port 8 1) (.port 7 1) := by unfold Net.HasWire; decide +kernel
  exact compiled_empty_impossible closed
    (show Schedule.Trace (RefFire oracle) [f0] r0 r1 from .cons fire0 .nil).steps
    fire1 ⟨rfl,rfl⟩ use (by decide) fuel env

theorem logical_count : NativeKeyedBetaFrontier.count r2.net
    (NativeRetainedFanNames.labelKey r2) 8 30 (fun _ => []) (.pin 0) = 2 := by decide +kernel

/-- Stronger old support succeeds despite failure of the empty-stack
shortcut. The conclusion is derived by the real beta frontier theorem. -/
theorem supported : NativeKeyedUseFrontier.Residual r2.net
    (NativeRetainedFanNames.labelKey r2) 9 8 30 [] (fun _ => []) (.pin 0) := by decide +kernel

theorem beta_develop : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead r3.net (NativeRetainedFanNames.labelKey r3) fuel [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedUseFrontier.root_develop wf2 fire2 rfl nonidentity old_root supported
  rw [show f2.negativeId = 8 from rfl,logical_count] at result
  exact result

theorem no_pairing : ∀ f ∈ [f0,f1,f2], f.action.pairing = none := by
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> rfl

end S8S10.PortOrigin.NativeKeyedCopiedOperand.Regression
