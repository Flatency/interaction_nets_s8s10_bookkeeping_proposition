import S8S10.NativeBinderArgumentReady
import S8S10.NativeKeyedAdminTrace
import S8S10.NativeKeyedCopiedOperandRegression

namespace S8S10.PortOrigin.NativeOrdinaryLexicalAncestry.Regression
open NativeKeyedCopiedOperand.Regression (source closed r0 r1 f0 fire0 afterOuter)
open NativeAnnLastWitness (oracle advance)
open NativeBalancedFanRead (rawRead)

/-- First create the existing shared argument by beta, then move real
root demand through lambda h. The inner beta remains physically unique
inside the shared argument. No lambda copy or D0 rule is involved. -/
def admin := frameOf oracle r1 1 0 .lam .nfrcNeg
def middle := advance r1 1 0 .lam .nfrcNeg
def beta := frameOf oracle middle 9 8 .lam .app
def finalState := advance middle 9 8 .lam .app

theorem admin_fire : RefFire oracle r1 admin middle := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem beta_fire : RefFire oracle middle beta finalState := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem pretrace : Schedule.Trace (RefFire oracle) [f0,admin] r0 middle :=
  .cons fire0 (.cons admin_fire .nil)

theorem allowed : ∀ f ∈ [f0,admin], NativeKeyedHistorySupport.Allowed f := by
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem selected : ActiveAt nativeSignature middle.net 9 8 .lam .app := by
  unfold ActiveAt Net.HasWire; decide +kernel

theorem operand_wire : middle.net.HasWire (.port 8 1) (.port 7 1) := by
  unfold Net.HasWire; decide +kernel

theorem operand_owner : (7,Tag.lam) ∈ middle.net.nodes := by decide +kernel

theorem nonidentity : ¬ middle.net.HasWire (.port 9 1) (.port 9 2) := by
  unfold Net.HasWire; decide +kernel

/-- The whole post-prefix lexical tree is inferred from closed compilation
and the real mixed history, with no computed endpoint read or Tree. -/
theorem inferred_tree : ∃ count t, Schedule.Steps Term.Beta count source t ∧
    NativeSemanticLexical.Tree middle.net [] (.pin 0) t :=
  compiled closed pretrace allowed

/-- Discharge the existing all-fuel old-root support obligation. This
proof does not use old_read, logical_count, or a local body certificate. -/
theorem ready (ctx) : NativeKeyedBetaNfrcTrace.BodyReady middle beta ctx :=
  NativeBinderArgumentReady.compiled_ready closed pretrace allowed selected operand_wire operand_owner

/-- Plug directly into the existing mixed-control trace interface. -/
theorem supported_suffix (ctx) : Schedule.Trace (NativeKeyedAdminTrace.SupportedFire oracle ctx)
    [admin,beta] r1 finalState :=
  .cons ⟨admin_fire,.inl rfl⟩ (.cons ⟨beta_fire,.inr ⟨rfl,nonidentity,ready ctx⟩⟩ .nil)

/-- Only the selected beta's OLD observation/count are evaluated; its
successor read is constructed by the existing root development theorem. -/
theorem old_read : rawRead middle.net (NativeRetainedFanNames.labelKey middle)
    40 [] (fun _ => []) (.pin 0) = some afterOuter := by decide +kernel

theorem logical_count : NativeKeyedBetaFrontier.count middle.net (NativeRetainedFanNames.labelKey middle)
    8 40 (fun _ => []) (.pin 0) = 2 := by decide +kernel

theorem two_logical_betas : ∃ u fuel, Schedule.Steps Term.Beta 2 afterOuter u ∧
    rawRead finalState.net (NativeRetainedFanNames.labelKey finalState)
      fuel [] (fun _ => []) (.pin 0) = some u := by
  have wf := reference_compiled_wellFormed closed pretrace.steps
  have result := NativeKeyedUseFrontier.root_develop wf beta_fire rfl nonidentity old_read
    (ready (fun _ => []) 40 afterOuter old_read)
  simpa only [show beta.negativeId = 8 from rfl,logical_count] using result

end S8S10.PortOrigin.NativeOrdinaryLexicalAncestry.Regression
