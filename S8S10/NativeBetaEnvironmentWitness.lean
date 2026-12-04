import S8S10.NativeBetaEnvironmentRename

/-! Two fixed compiler regressions for the environment theorem: an open
variable argument, and an argument with its own lambda. The post-beta read
is assembled from transported old reads and physical views; it is neither
an input nor proved by evaluating the desired final readback.
-/
namespace S8S10.PortOrigin.NativeBetaEnvironmentRename.Witness

open DemandTransparentRead (readAt view ReadsAt)
open NativeResidualBetaNonDirect (ReadSafe)

def argument (higher : Bool) : Term :=
  if higher then .lam (.app (.var 0) (.var 1)) else .var 0

def chain (a b c d : Term) : Term := .app (.app (.app a b) c) d

def body : Term := .lam (chain (.var 0) (.var 1) (.var 1) (.var 2))
def source (higher : Bool) : Term :=
  .lam (.app (.lam (.var 0)) (.app (.lam body) (argument higher)))
def shifted (higher : Bool) : Term := (argument higher).rename (fun k => 1+k)
def target (higher : Bool) : Term :=
  .lam (.lam (chain (.var 0) (shifted higher) (shifted higher) (.var 1)))
def oracle : Oracle := fun _ _ _ => false
def initial (b : Bool) : RefState := refInit (fun _ => true) (source b)
def first (b : Bool) : Frame := frameOf oracle (initial b) 3 2 .lam .app
def once (b : Bool) : RefState := ⟨IdentityBetaContext.after (initial b).net 3 2,[first b]⟩
def second (b : Bool) : Frame := frameOf oracle (once b) 5 4 .lam .app
def twice (b : Bool) : RefState := ⟨IdentityBetaContext.after (once b).net 5 4,[second b,first b]⟩

theorem closed (b) : (source b).Closed := by
  cases b <;> simp [source,argument,body,chain,Term.Closed,Term.Scoped]

private theorem first_active (b) : ActiveAt nativeSignature (initial b).net 3 2 .lam .app := by
  cases b <;> unfold ActiveAt Net.HasWire <;> decide +kernel
private theorem second_active (b) : ActiveAt nativeSignature (once b).net 5 4 .lam .app := by
  cases b <;> unfold ActiveAt Net.HasWire <;> decide +kernel

theorem first_fire (b) : RefFire oracle (initial b) (first b) (once b) :=
  .fire (first_active b) (IdentityBetaContext.native_patch false)
theorem second_fire (b) : RefFire oracle (once b) (second b) (twice b) :=
  .fire (second_active b) (IdentityBetaContext.native_patch false)

theorem two_betas (b) : Schedule.Trace (RefFire oracle) [first b,second b] (initial b) (twice b) ∧
    (first b).action = ⟨.lam,.app,none⟩ ∧ (second b).action = ⟨.lam,.app,none⟩ :=
  ⟨.cons (first_fire b) (.cons (second_fire b) .nil),rfl,rfl⟩

private theorem wf (b) : (once b).net.WellFormed nativeSignature [.neg] :=
  (first_fire b).wellFormed (compileRoot_wellFormed _ _ (closed b))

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

private theorem binder_safe (mate : Readback.mate g e = some (.port n 1))
    (layer : view g e = .binder n) (away : n ≠ i ∧ n ≠ j) : ReadSafe g i j (k+1) e :=
  safe_step mate away (by rw [layer]; trivial)

theorem operand_read (b) : readAt (once b).net 4 [1] (.port 4 1) = some (argument b) := by
  cases b <;> decide +kernel

theorem operand_safe (b) : ReadSafe (once b).net 5 4 4 (.port 4 1) := by
  cases b
  · apply safe_step (n := 11) (slot := 2) (by decide +kernel) (by decide)
    change (Endpoint.port 11 0).away 5 4 ∧ ReadSafe _ 5 4 3 (.port 11 0)
    refine ⟨by simp [Endpoint.away],?_⟩
    exact binder_safe (n := 1) (by decide +kernel) (by rfl) (by decide)
  · apply safe_step (n := 11) (slot := 0) (by decide +kernel) (by decide)
    change (Endpoint.port 11 2).away 5 4 ∧ ReadSafe _ 5 4 3 (.port 11 2)
    refine ⟨by simp [Endpoint.away],?_⟩
    apply safe_step (n := 12) (slot := 2) (by decide +kernel) (by decide)
    change ((Endpoint.port 12 0).away 5 4 ∧ ReadSafe _ 5 4 2 (.port 12 0)) ∧
      ((Endpoint.port 12 1).away 5 4 ∧ ReadSafe _ 5 4 2 (.port 12 1))
    refine ⟨⟨by simp [Endpoint.away],?_⟩,⟨by simp [Endpoint.away],?_⟩⟩
    · exact binder_safe (n := 11) (by decide +kernel) (by rfl) (by decide)
    · apply safe_step (n := 13) (slot := 2) (by decide +kernel) (by decide)
      change (Endpoint.port 13 0).away 5 4 ∧ ReadSafe _ 5 4 1 (.port 13 0)
      exact ⟨by simp [Endpoint.away],binder_safe (n := 1) (by decide +kernel) (by rfl) (by decide)⟩

private theorem paths (b) :
    Compiler.BinderReadPath (once b).net (.port 9 1) (.port 5 1) ∧
    Compiler.BinderReadPath (once b).net (.port 8 1) (.port 5 1) := by
  have fan : (10,Tag.dupNeg) ∈ (once b).net.nodes := by cases b <;> decide +kernel
  have last : (once b).net.HasWire (.port 10 0) (.port 5 1) := by
    cases b <;> unfold Net.HasWire <;> decide +kernel
  exact ⟨.via (by cases b <;> unfold Net.HasWire <;> decide +kernel) (.inl rfl) fan (.direct last),
    .via (by cases b <;> unfold Net.HasWire <;> decide +kernel) (.inr rfl) fan (.direct last)⟩

private theorem fresh : ∀ n ∈ ([1] : List Nat), n ∉ ([6] : List Nat) := by simp

/-- Both substituted copies under z are obtained using the new weakening
lemma. In the higher-order case the argument's local q stays at index 0. -/
theorem inserted_reads (b) :
    ReadsAt (twice b).net [6,1] (.port 9 1) (shifted b) ∧
    ReadsAt (twice b).net [6,1] (.port 8 1) (shifted b) := by
  have p := paths b
  exact ⟨argument_at_use_weaken (wf b) (second_active b) p.1 (by simp [Endpoint.away])
      (operand_safe b) (operand_read b) fresh,
    argument_at_use_weaken (wf b) (second_active b) p.2 (by simp [Endpoint.away])
      (operand_safe b) (operand_read b) fresh⟩

private def yfan (b : Bool) : Nat := if b then 13 else 11

private theorem outer_safe (b) : ReadSafe (once b).net 5 4 2 (.port 7 1) := by
  apply safe_step (n := yfan b) (slot := 1) (by cases b <;> decide +kernel) (by cases b <;> decide)
  have layer : view (once b).net (.port 7 1) = .follow (.port (yfan b) 0) := by cases b <;> rfl
  rw [layer]
  exact ⟨by cases b <;> simp [Endpoint.away,yfan],
    binder_safe (n := 1) (by cases b <;> decide +kernel) (by cases b <;> rfl) (by decide)⟩

/-- The old ambient y is re-read in Γ=[y], physically transported, and
weakened to [z,y]. This supplies index 1 rather than leaving the old index 2. -/
theorem outer_read (b) : readAt (twice b).net 2 [6,1] (.port 7 1) = some (.var 1) := by
  exact retained_rename (wf b) (second_active b) (outer_safe b)
    (show readAt (once b).net 2 [1] (.port 7 1) = some (.var 0) by cases b <;> decide +kernel)
    (by simp [Endpoint.away]) (lookup_weaken fresh)

private theorem local_read (b) : readAt (twice b).net 1 [6,1] (.port 9 0) = some (.var 0) := by
  have safe : ReadSafe (once b).net 5 4 1 (.port 9 0) :=
    binder_safe (n := 6) (by cases b <;> decide +kernel) (by cases b <;> rfl) (by decide)
  exact retained_rename (ρ := id) (wf b) (second_active b) safe
    (show readAt (once b).net 1 [6,1] (.port 9 0) = some (.var 0) by cases b <;> decide +kernel)
    (by simp [Endpoint.away]) (fun _ _ hit => hit)

private theorem app_read (layer : view g e = .application f a)
    (left : ReadsAt g env f t) (right : ReadsAt g env a u) : ReadsAt g env e (.app t u) := by
  obtain ⟨k,hk⟩ := left
  obtain ⟨l,hl⟩ := right
  exact ⟨max k l+1,by simp only [readAt,layer,
    DemandTransparentRead.readAt_mono hk (Nat.le_max_left k l),
    DemandTransparentRead.readAt_mono hl (Nat.le_max_right k l),Option.bind_some,Option.map_some]⟩

private theorem lam_read (layer : view g e = .abstraction n)
    (read : ReadsAt g (n :: env) (.port n 2) t) : ReadsAt g env e (.lam t) := by
  obtain ⟨k,hit⟩ := read
  exact ⟨k+1,by simp only [readAt,layer,hit,Option.map_some]⟩

/-- The pre-body leaves are precisely 0,1,1,2. This is an old-net regression
check, not a post-read assumption supplied to the transport theorem. -/
theorem pre_body (b) : readAt (once b).net 6 [6,5,1] (.port 6 2) =
    some (chain (.var 0) (.var 1) (.var 1) (.var 2)) := by cases b <;> decide +kernel

theorem post_body (b) : ReadsAt (twice b).net [6,1] (.port 6 2)
    (chain (.var 0) (shifted b) (shifted b) (.var 1)) := by
  have ins := inserted_reads b
  have left := app_read (show view (twice b).net (.port 8 0) = .application (.port 9 0) (.port 9 1) by cases b <;> rfl)
    ⟨1,local_read b⟩ ins.1
  have mid := app_read (show view (twice b).net (.port 7 0) = .application (.port 8 0) (.port 8 1) by cases b <;> rfl)
    left ins.2
  exact app_read (by cases b <;> rfl) mid ⟨2,outer_read b⟩

theorem root_read (b) : DemandTransparentRead.ReadsRoot (twice b).net (target b) := by
  have inner := lam_read (show view (twice b).net (.port 1 2) = .abstraction 6 by cases b <;> rfl) (post_body b)
  have outer := lam_read (show view (twice b).net (.port 0 0) = .abstraction 1 by cases b <;> rfl) inner
  obtain ⟨k,read⟩ := outer
  have demand : view (twice b).net (.pin 0) = .follow (.port 0 0) := by cases b <;> rfl
  exact ⟨k+1,by simpa only [readAt,demand] using read⟩

theorem source_steps (b) : Schedule.Steps Term.Beta 2 (source b) (target b) := by
  cases b <;> exact .cons (Term.Beta.body (Term.Beta.contract (.var 0) _))
    (.cons (Term.Beta.body (Term.Beta.contract body _)) .nil)

theorem second_nondirect (b) : ¬ (once b).net.HasWire (.port 5 1) (.port 5 2) := by
  cases b <;> unfold Net.HasWire <;> decide +kernel

theorem variable_indices : shifted false = .var 1 := rfl
theorem lambda_indices : shifted true = .lam (.app (.var 0) (.var 2)) := rfl

end S8S10.PortOrigin.NativeBetaEnvironmentRename.Witness
