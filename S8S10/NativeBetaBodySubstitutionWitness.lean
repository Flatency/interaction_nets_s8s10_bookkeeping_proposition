import S8S10.NativeBetaBodySubstitution
import S8S10.NativeBetaEnvironmentWitness

/-! The two prior compiled trajectories now invoke one whole-body theorem.
Only old reads/support and the old result wire are checked by computation;
no final read or manually assembled body tree is used as a certificate. -/
namespace S8S10.PortOrigin.NativeBetaBodySubstitution.Witness
open DemandTransparentRead (readAt view ReadsAt)
open NativeBetaEnvironmentRename.Witness

private theorem wf (b) : (once b).net.WellFormed nativeSignature [.neg] :=
  (first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b))
private theorem active (b) : ActiveAt nativeSignature (once b).net 5 4 .lam .app := by
  cases b <;> unfold ActiveAt Net.HasWire <;> decide +kernel

/-- Includes lambda descent, applications, transparent fan hops, selected x
leaves, the unchanged local z, and the lowered ambient y. -/
theorem old_support (b) : supported (once b).net 5 4 [1] 7 [] (.port 5 2) = true := by
  cases b <;> decide +kernel

theorem old_body (b) : readAt (once b).net 7 [5,1] (.port 5 2) = some body := by
  cases b <;> decide +kernel

/-- One invocation covers the entire body, with its root moved by the
installed body/result seam. The conclusion is ordinary source instantiate. -/
theorem substituted_body (b) : ReadsAt (twice b).net [1] (.port 1 2)
    (body.instantiate (argument b)) := by
  apply body_instantiate (wf b) (active b) (operand_safe b) (operand_read b) (old_support b) (old_body b)
  exact body_link (wf b) (active b)
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
    (by cases b <;> unfold Net.HasWire <;> decide +kernel) (by simp [Endpoint.away])

/-- Only the unchanged outer lambda and demand wrapper remain. No repeated
manual application/fan/binder assembly is needed in either regression. -/
theorem root_read (b) : DemandTransparentRead.ReadsRoot (twice b).net (target b) := by
  obtain ⟨k,read⟩ := substituted_body b
  have outer : view (twice b).net (.port 0 0) = .abstraction 1 := by cases b <;> rfl
  have demand : view (twice b).net (.pin 0) = .follow (.port 0 0) := by cases b <;> rfl
  have eq : (body.instantiate (argument b)).lam = target b := by cases b <;> rfl
  exact ⟨k+2,by simp only [readAt,demand,outer,read,Option.map_some,eq]⟩

theorem compiled_correspondence (b) :
    Schedule.Trace (RefFire oracle) [first b,second b] (initial b) (twice b) ∧
    Schedule.Steps Term.Beta 2 (source b) (target b) ∧
    DemandTransparentRead.ReadsRoot (twice b).net (target b) :=
  ⟨(two_betas b).1,source_steps b,root_read b⟩

/-- A minimal incompleteness of this sufficient interface: the first beta
has the direct identity body x at the deleted LAM body port. Its old read
succeeds, but that selected root is not a surviving seam use. The actual
first-fire proof still exists; rejection does not imply beta failure. -/
theorem selected_root_rejected (b) :
    readAt (initial b).net 1 [3,1] (.port 3 2) = some (.var 0) ∧
    supported (initial b).net 3 2 [1] 1 [] (.port 3 2) = false := by
  cases b <;> decide +kernel

end S8S10.PortOrigin.NativeBetaBodySubstitution.Witness
