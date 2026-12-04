import S8S10.NativeBetaBinderDelete
import S8S10.NativeBetaEnvironmentWitness

/-! Fixed duplicate-ID checks and the two compiled nested-beta regressions
from #11. The new outer-variable read is derived from its original full
lexical environment [z,x,y]; the replacement leaves use the physical seam.
No post-read evaluation or assumed post-read is used for these branches. -/
namespace S8S10.PortOrigin.NativeBetaBinderDelete.Examples

open DemandTransparentRead (readAt view ReadsAt)
open NativeResidualBetaNonDirect (ReadSafe)
open NativeBetaEnvironmentRename.Witness

def identityNet : Net Tag := compileRoot (fun _ => true) (.lam (.var 0))

/-- Deleting a shadowed duplicate permits reading the same node ID. -/
theorem shadowed_duplicate : readAt identityNet 1 [1] (.port 1 2) = some (.var 0) := by
  exact read_delete_checked (pre := [1]) (removed := 1) (tail := [])
    (show readAt identityNet 1 [1,1] (.port 1 2) = some (.var 0) by decide +kernel)
    (by decide +kernel)

/-- Without the no-selected-frame premise even a compiled identity fails. -/
theorem selected_unique_fails :
    readAt identityNet 1 [1] (.port 1 2) = some (.var 0) ∧
    unusedAt identityNet 1 [1] (.port 1 2) 0 = false ∧
    readAt identityNet 1 [] (.port 1 2) = none := by decide +kernel

/-- Avoidance characterizes frame selection, not every accidental equality
of the final numeric term: deleting the first of two equal IDs can coincide. -/
theorem selected_duplicate_coincides :
    readAt identityNet 1 [1,1] (.port 1 2) = some (.var 0) ∧
    unusedAt identityNet 1 [1,1] (.port 1 2) 0 = false ∧
    readAt identityNet 1 [1] (.port 1 2) = some (.var 0) := by decide +kernel

/-- Entering a lambda protects its local zero even when its ID is repeated. -/
theorem lambda_shadowing : readAt identityNet 2 [] (.port 0 0) = some (.lam (.var 0)) := by
  exact read_delete_checked (pre := []) (removed := 1) (tail := [])
    (show readAt identityNet 2 [1] (.port 0 0) = some (.lam (.var 0)) by decide +kernel)
    (by decide +kernel)

/-- #11's total lookup map cannot express deletion of a selected owner. -/
theorem no_total_lookup : ¬ NativeBetaEnvironmentRename.LookupMap [6,5,1] [6,1] (lower 1) := by
  intro h
  have impossible := h 5 1 (by decide)
  contradiction

private theorem wf (b) : (once b).net.WellFormed nativeSignature [.neg] :=
  (first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b))

private theorem active (b) : ActiveAt nativeSignature (once b).net 5 4 .lam .app := by
  cases b <;> unfold ActiveAt Net.HasWire <;> decide +kernel

private theorem safe_step (mate : Readback.mate g e = some (.port n slot))
    (away : n ≠ i ∧ n ≠ j)
    (children : match view g e with
      | .abstraction m => (Endpoint.port m 2).away i j ∧ ReadSafe g i j k (.port m 2)
      | .application f a => (f.away i j ∧ ReadSafe g i j k f) ∧ (a.away i j ∧ ReadSafe g i j k a)
      | .follow next => next.away i j ∧ ReadSafe g i j k next
      | _ => True) : ReadSafe g i j (k+1) e := by
  refine ⟨?_,children⟩
  intro m s hit
  rw [mate] at hit
  obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj hit)
  exact away

private def yfan (b : Bool) : Nat := if b then 13 else 11

private theorem outer_safe (b) : ReadSafe (once b).net 5 4 2 (.port 7 1) := by
  apply safe_step (n := yfan b) (slot := 1) (by cases b <;> decide +kernel) (by cases b <;> decide)
  have layer : view (once b).net (.port 7 1) = .follow (.port (yfan b) 0) := by cases b <;> rfl
  rw [layer]
  refine ⟨by cases b <;> simp [Endpoint.away,yfan],?_⟩
  apply safe_step (n := 1) (slot := 1) (by cases b <;> decide +kernel) (by decide)
  have binder : view (once b).net (.port (yfan b) 0) = .binder 1 := by cases b <;> rfl
  rw [binder]
  trivial

/-- The old full-environment index 2 is lowered to 1 by the general lemma,
through the actual second physical beta, without re-reading in [y]. -/
theorem outer_lowered (b) : readAt (twice b).net 2 [6,1] (.port 7 1) = some (.var 1) := by
  exact retained_delete (pre := [6]) (removed := 5) (tail := [1])
    (wf b) (active b) (outer_safe b)
    (show readAt (once b).net 2 [6,5,1] (.port 7 1) = some (.var 2) by cases b <;> decide +kernel)
    (by simp [Endpoint.away]) (by decide)

private theorem paths (b) :
    Compiler.BinderReadPath (once b).net (.port 9 1) (.port 5 1) ∧
    Compiler.BinderReadPath (once b).net (.port 8 1) (.port 5 1) := by
  have fan : (10,Tag.dupNeg) ∈ (once b).net.nodes := by cases b <;> decide +kernel
  have last : (once b).net.HasWire (.port 10 0) (.port 5 1) := by
    cases b <;> unfold Net.HasWire <;> decide +kernel
  exact ⟨.via (by cases b <;> unfold Net.HasWire <;> decide +kernel) (.inl rfl) fan (.direct last),
    .via (by cases b <;> unfold Net.HasWire <;> decide +kernel) (.inr rfl) fan (.direct last)⟩

/-- The complementary selected-cut branches consume the checked first-index
lookup and the two physical non-direct binder paths. -/
theorem cut_replaced (b) :
    ReadsAt (twice b).net [6,1] (.port 9 1) (shifted b) ∧
    ReadsAt (twice b).net [6,1] (.port 8 1) (shifted b) := by
  have p := paths b
  exact ⟨substitute_cut_leaf (locals := [6]) (wf b) (active b) (by decide) p.1
      (by simp [Endpoint.away]) (operand_safe b) (operand_read b) (by simp),
    substitute_cut_leaf (locals := [6]) (wf b) (active b) (by decide) p.2
      (by simp [Endpoint.away]) (operand_safe b) (operand_read b) (by simp)⟩

/-- One regression certificate combines both complementary branches with
the actual two-fire compiled trace. It makes no whole-body claim. -/
theorem compiled_branches (b) :
    Schedule.Trace (RefFire oracle) [first b,second b] (initial b) (twice b) ∧
    readAt (twice b).net 2 [6,1] (.port 7 1) = some (.var 1) ∧
    ReadsAt (twice b).net [6,1] (.port 9 1) (shifted b) ∧
    ReadsAt (twice b).net [6,1] (.port 8 1) (shifted b) :=
  ⟨(two_betas b).1,outer_lowered b,cut_replaced b⟩

end S8S10.PortOrigin.NativeBetaBinderDelete.Examples
