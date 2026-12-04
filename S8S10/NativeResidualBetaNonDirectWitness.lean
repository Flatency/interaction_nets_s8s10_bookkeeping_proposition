import S8S10.NativeResidualBetaNonDirect

/-! A single structural reachability witness, not a search over source terms.
`λz. (λw.w) ((λx.x x) z)` has two successive physical beta firings.
The second uses the compiled negative fan and substitutes the open argument z.
The output read below is obtained from `reachable_firing`, not computed as an
assumption. Small kernel decisions establish only the physical preconditions.
-/
namespace S8S10.PortOrigin.NativeResidualBetaNonDirect.Witness

open DemandTransparentRead (readAt view ReadsAt ReadsRoot)

def source : Term := .lam (.app (.lam (.var 0)) (.app (.lam (.app (.var 0) (.var 0))) (.var 0)))
def middle : Term := .lam (.app (.lam (.app (.var 0) (.var 0))) (.var 0))
def target : Term := .lam (.app (.var 0) (.var 0))
def oracle : Oracle := fun _ _ _ => false
def initial : RefState := refInit (fun _ => true) source
def first : Frame := frameOf oracle initial 3 2 .lam .app
def once : RefState := ⟨IdentityBetaContext.after initial.net 3 2,[first]⟩
def second : Frame := frameOf oracle once 5 4 .lam .app
def twice : RefState := ⟨IdentityBetaContext.after once.net 5 4,[second,first]⟩

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]

private theorem first_active : ActiveAt nativeSignature initial.net 3 2 .lam .app := by
  unfold ActiveAt Net.HasWire
  decide +kernel

private theorem second_active : ActiveAt nativeSignature once.net 5 4 .lam .app := by
  unfold ActiveAt Net.HasWire
  decide +kernel

theorem first_fire : RefFire oracle initial first once :=
  .fire first_active (IdentityBetaContext.native_patch false)

theorem second_fire : RefFire oracle once second twice :=
  .fire second_active (IdentityBetaContext.native_patch false)

theorem two_physical_betas : Schedule.Trace (RefFire oracle) [first,second] initial twice ∧
    first.action = ⟨.lam,.app,none⟩ ∧ second.action = ⟨.lam,.app,none⟩ :=
  ⟨.cons first_fire (.cons second_fire .nil),rfl,rfl⟩

/-- The original compiler's shared binder survives the first contraction. -/
theorem shape : Diagonal once.net 5 4 6 := by
  apply diagonal_of_fan (d := 7)
  · decide +kernel
  · decide
  all_goals first | (unfold Net.HasWire; decide +kernel) | decide +kernel

private theorem result_wire : once.net.HasWire (.port 4 2) (.port 1 2) := by
  unfold Net.HasWire
  decide +kernel

/-- A genuinely open operand, read in the surviving outer lambda's stack. -/
theorem operand : readAt once.net 1 [1] (.port 4 1) = some (.var 0) := by decide +kernel

theorem operand_safe : ReadSafe once.net 5 4 1 (.port 4 1) := by
  constructor
  · intro n s h
    have mate : Readback.mate once.net (.port 4 1) = some (.port 1 1) := by decide +kernel
    rw [mate] at h
    obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj h)
    decide
  · change True
    trivial

/-- The second physical beta is non-direct, and its output body is derived
from the installed seams and the old open operand, using the general theorem. -/
theorem second_correspondence :
    ReadsAt once.net [1] (.port 1 2) (.app (.lam (.app (.var 0) (.var 0))) (.var 0)) ∧
    Term.Beta (.app (.lam (.app (.var 0) (.var 0))) (.var 0)) (.app (.var 0) (.var 0)) ∧
    ReadsAt twice.net [1] (.port 1 2) (.app (.var 0) (.var 0)) ∧
    ¬ once.net.HasWire (.port 5 1) (.port 5 2) := by
  exact reachable_firing closed (Schedule.Steps.cons ⟨first,first_fire⟩ .nil)
    second_fire rfl shape result_wire (by change 1 ≠ 5 ∧ 1 ≠ 4; decide) operand_safe operand

private theorem root_of_body (g : Net Tag)
    (demand : view g (.pin 0) = .follow (.port 0 0))
    (lambda : view g (.port 0 0) = .abstraction 1)
    (body : ReadsAt g [1] (.port 1 2) b) : DemandTransparentRead.ReadsRoot g (.lam b) := by
  obtain ⟨k,read⟩ := body
  exact ⟨k+2,by simp only [readAt,demand,lambda,read,Option.map_some]⟩

/-- Both the source two-step beta path and the second physical prefix's
root observation, including the ambient binder of the open argument. -/
theorem root_correspondence : Schedule.Steps Term.Beta 2 source target ∧
    DemandTransparentRead.ReadsRoot once.net middle ∧ DemandTransparentRead.ReadsRoot twice.net target := by
  have local_ := second_correspondence
  refine ⟨.cons (Term.Beta.body (Term.Beta.contract (.var 0) _))
    (.cons (Term.Beta.body local_.2.1) .nil),?_,?_⟩
  · exact root_of_body once.net (by rfl) (by rfl) local_.1
  · exact root_of_body twice.net (by rfl) (by rfl) local_.2.2.1

end S8S10.PortOrigin.NativeResidualBetaNonDirect.Witness
