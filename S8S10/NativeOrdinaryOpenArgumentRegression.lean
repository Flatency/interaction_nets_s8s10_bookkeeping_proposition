import S8S10.NativeOrdinaryOpenArgument
import S8S10.NativeKeyedAdminTrace
import S8S10.NativeAnnLastWitness

namespace S8S10.PortOrigin.NativeOrdinaryOpenArgument.Regression
open NativeKeyedBodyHeads (Descends)
open NativeBalancedFanRead (rawMove)

/-- λh.(λx.(h x) x)(λz.(λu.u u)(h z)), all APP. -/
def source : Term := .lam (.app (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))
  (.lam (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 1) (.var 0)))))
def argument : Term := .lam (.app (.lam (.app (.var 0) (.var 0))) (.app (.var 1) (.var 0)))
def afterOuter : Term := .lam (.app (.app (.var 0) argument) argument)
def r0 := refInit (fun _ => true) source
def f0 := frameOf NativeAnnLastWitness.oracle r0 3 2 .lam .app
def r1 := NativeAnnLastWitness.advance r0 3 2 .lam .app

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
theorem fire0 : RefFire NativeAnnLastWitness.oracle r0 f0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
open NativeAnnLastWitness (oracle advance)
open NativeBalancedFanRead (rawRead)

/-- First share the lambda argument by beta, then move real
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

theorem operand_application : middle.net.HasWire (.port 8 1) (.port 12 2) ∧
    (12,Tag.app) ∈ middle.net.nodes := by
  unfold Net.HasWire; decide +kernel

def branch := FanContext.push (NativeRetainedFanNames.labelKey middle 6 .dupNeg)
  false (fun _ => [])

theorem operand_path : Descends (rawMove middle.net (NativeRetainedFanNames.labelKey middle))
    [] (fun _ => []) (.pin 0) [7,14] branch (.port 8 1) := by
  apply Descends.lam (n := 14) rfl
  apply Descends.follow (f := .port 16 0) rfl
  apply Descends.fn rfl
  apply Descends.arg rfl
  apply Descends.follow (f := .port 6 0) rfl
  apply Descends.lam (n := 7) rfl
  exact Descends.arg rfl .here

theorem operand_read : DemandTransparentRead.readAt middle.net 20 [7,14] (.port 8 1) =
    some (.app (.var 1) (.var 0)) := by decide +kernel

/-- The lambda-free hypothesis is needed for the outer-owner lemma as
stated: a larger ordinary-readable subtree in this SAME reachable graph
queries its own internal z binder. This is not a beta semantic failure. -/
theorem query_owner_need_not_be_outer :
    DemandTransparentRead.readAt middle.net 20 [14] (.port 5 1) = some argument ∧
    7 ∈ NativeKeyedBetaScopeDemand.queried
      (rawMove middle.net (NativeRetainedFanNames.labelKey middle)) 20 (fun _ => []) (.port 5 1) ∧
    7 ∉ ([14] : List Nat) := by decide +kernel

theorem nonidentity : ¬ middle.net.HasWire (.port 9 1) (.port 9 2) := by
  unfold Net.HasWire; decide +kernel

/-- The whole post-prefix lexical tree is inferred from closed compilation
and the real mixed history, with no computed endpoint read or Tree. -/
theorem inferred_tree : ∃ count t, Schedule.Steps Term.Beta count source t ∧
    NativeSemanticLexical.Tree middle.net [] (.pin 0) t :=
  NativeOrdinaryLexicalAncestry.compiled closed pretrace allowed

/-- Discharge the existing all-fuel old-root support obligation. This
proof uses only the old operand observation/path; it does not use
old_read, logical_count, or a local body certificate. -/
theorem ready (ctx) : NativeKeyedBetaNfrcTrace.BodyReady middle beta ctx :=
  compiled_ready closed pretrace allowed selected operand_path operand_read rfl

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

end S8S10.PortOrigin.NativeOrdinaryOpenArgument.Regression
