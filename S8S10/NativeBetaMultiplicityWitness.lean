import S8S10.NativeBetaReadableDevelopment

/-! Two targeted tests of the structural theorem, not a term enumeration.
All computations concern old reads/developments and actual RefFire guards.
The post-root readings are supplied by the general inferred-support proof.
-/
namespace S8S10.PortOrigin.NativeBetaReadableDevelopment.Witness
open DemandTransparentRead (readAt)

def copies (b : Bool) : Nat := if b then 2 else 0
def spine : Nat → Term → Term → Term
  | 0,h,_ => h
  | n+1,h,a => .app (spine n h a) a

def body (b : Bool) : Term := spine (copies b) (.app (.var 2) (.var 1)) (.var 0)
def operand : Term := .app (.lam (.app (.var 2) (.var 0))) (.var 0)
def source (b : Bool) : Term := .lam (.lam (.app (.lam (body b)) operand))
def middle (b : Bool) : Term := .lam (.lam ((body b).instantiate operand))
def target (b : Bool) : Term := .lam (.lam (spine (copies b) (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0))))
def oracle : Oracle := fun _ _ _ => false
def initial (b : Bool) : RefState := refInit (fun _ => true) (source b)
def first (b : Bool) : Frame := frameOf oracle (initial b) 4 3 .lam .app
def once (b : Bool) : RefState := ⟨IdentityBetaContext.after (initial b).net 4 3,[first b]⟩
def secondLam (b : Bool) : Nat := if b then 10 else 8
def secondApp (b : Bool) : Nat := if b then 9 else 7
def second (b : Bool) : Frame := frameOf oracle (once b) (secondLam b) (secondApp b) .lam .app
def twice (b : Bool) : RefState := ⟨IdentityBetaContext.after (once b).net (secondLam b) (secondApp b),[second b,first b]⟩

theorem closed (b) : (source b).Closed := by
  cases b <;> simp [source,body,spine,copies,operand,Term.Closed,Term.Scoped]

private theorem first_active (b) : ActiveAt nativeSignature (initial b).net 4 3 .lam .app := by
  cases b <;> unfold ActiveAt Net.HasWire <;> decide +kernel
private theorem second_active (b) : ActiveAt nativeSignature (once b).net (secondLam b) (secondApp b) .lam .app := by
  cases b <;> unfold ActiveAt Net.HasWire <;> decide +kernel

theorem first_fire (b) : RefFire oracle (initial b) (first b) (once b) :=
  .fire (first_active b) (IdentityBetaContext.native_patch false)
theorem second_fire (b) : RefFire oracle (once b) (second b) (twice b) :=
  .fire (second_active b) (IdentityBetaContext.native_patch false)

theorem first_nondirect (b) : ¬ (initial b).net.HasWire (.port 4 1) (.port 4 2) := by
  cases b <;> unfold Net.HasWire <;> decide +kernel
theorem second_nondirect (b) : ¬ (once b).net.HasWire (.port (secondLam b) 1) (.port (secondLam b) 2) := by
  cases b <;> unfold Net.HasWire <;> decide +kernel

theorem run (b) : Schedule.Trace (RefFire oracle) [first b,second b] (initial b) (twice b) :=
  .cons (first_fire b) (.cons (second_fire b) .nil)

theorem structural_frames (b) : ∀ f ∈ [first b,second b], f.action = ⟨.lam,.app,none⟩ ∧
    ¬ f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨rfl,first_nondirect b⟩
  · have eq := List.mem_singleton.mp mem
    subst f
    exact ⟨rfl,second_nondirect b⟩

private theorem first_old (b) : readAt (initial b).net 30 [] (.pin 0) = some (source b) := by
  cases b <;> decide +kernel
private theorem second_old (b) : readAt (once b).net 30 [] (.pin 0) = some (middle b) := by
  cases b <;> decide +kernel

theorem first_development (b) : developAt (initial b).net 3 30 [] (.pin 0) = some (middle b,1) := by
  cases b <;> decide +kernel

theorem second_development (b) : developAt (once b).net (secondApp b) 30 [] (.pin 0) = some (target b,copies b) := by
  cases b <;> decide +kernel

theorem first_read (b) : Schedule.Steps Term.Beta 1 (source b) (middle b) ∧
    DemandTransparentRead.ReadsRoot (once b).net (middle b) := by
  obtain ⟨w,count,computed,steps,read⟩ := root_develop (compileRoot_wellFormed _ _ (closed b))
    (first_active b) (first_nondirect b) (first_old b)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (computed.symm.trans (first_development b)))
  exact ⟨steps,read⟩

/-- The second physical beta contributes 0 or 2 logical contractions. -/
theorem second_read (b) : Schedule.Steps Term.Beta (copies b) (middle b) (target b) ∧
    DemandTransparentRead.ReadsRoot (twice b).net (target b) := by
  have wf := (first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b))
  obtain ⟨w,count,computed,steps,read⟩ := root_develop wf
    (second_active b) (second_nondirect b) (second_old b)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (computed.symm.trans (second_development b)))
  exact ⟨steps,read⟩

/-- The examples instantiate the unbounded structural compiled-trace class. -/
theorem classified (b) : ∃ count w, Schedule.Steps Term.Beta count (source b) w ∧
    DemandTransparentRead.ReadsRoot (twice b).net w :=
  compiled_trace (closed b) (run b) (structural_frames b)

theorem frame_check (b) : nonDirectFrames [first b,second b] = true :=
  nonDirectFrames_iff.mpr (structural_frames b)

/-- Well-formedness plus an arbitrary successful old read does not preserve
all consulted nodes: the selected APP itself is intentionally deleted. -/
theorem selected_head_rejected (b) :
    readAt (initial b).net 20 [2,1] (.port 2 2) = some (.app (.lam (body b)) operand) ∧
    NativeBetaBodySubstitution.headKept (initial b).net 4 3 (.port 2 2) = false := by
  cases b <;> decide +kernel

def scopeNet : Net Tag := compileRoot (fun _ => true) (.lam (.var 0))

/-- This is an arbitrary-stack counterexample, not a beta failure: the
stack already contains the lambda about to be entered. The graph itself
is a well-formed compiled input. Actual empty-root ancestry rules it out. -/
theorem arbitrary_stack_freshness_fails :
    scopeNet.WellFormed nativeSignature [.neg] ∧
    readAt scopeNet 2 [1] (.port 0 0) = some (.lam (.var 0)) ∧
    NativeBetaScopeHistory.freshAt scopeNet 2 [1] (.port 0 0) = false := by
  exact ⟨compileRoot_wellFormed _ _ (by simp [Term.Closed,Term.Scoped]),by decide +kernel⟩

theorem arbitrary_stack_has_no_ancestry : ¬ NativeBetaScopeHistory.Ancestors scopeNet [1] 2 := by
  intro history
  have no := NativeBetaScopeHistory.lambda_fresh history
    (show readAt scopeNet 1 [1,1] (.port 1 2) = some (.var 0) by decide +kernel)
  exact no (by simp)

end S8S10.PortOrigin.NativeBetaReadableDevelopment.Witness
