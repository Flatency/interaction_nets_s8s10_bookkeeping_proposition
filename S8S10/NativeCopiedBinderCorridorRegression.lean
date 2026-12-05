import S8S10.NativeCopiedBinderLeaf
import S8S10.NativeKeyedCopiedOperandRegression

namespace S8S10.PortOrigin.NativeCopiedBinderCorridor.Regression
open NativeAnnLastWitness (oracle advance)
open Schedule (Trace)
open SourceTableSemantics (Fires Reader)

private def delta : Term := .lam (.app (.var 0) (.var 0))
def source : Term := .app delta delta
def s0 := refInit (fun _ => true) source
def f0 := frameOf oracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf oracle s1 5 4 .lam .dupNeg
def s2 := advance s1 5 4 .lam .dupNeg

private theorem closed : source.Closed := by simp [source,delta,Term.Closed,Term.Scoped]
private theorem first : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem copy : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

private theorem active : ActiveAt nativeSignature s1.net 5 4 .lam .dupNeg := by
  unfold ActiveAt Net.HasWire; decide +kernel

private theorem reg : FanNativeWires.Regular s1.net :=
  .of_wellFormed (reference_compiled_wellFormed closed
    (show Trace (RefFire oracle) [f0] s0 s1 from .cons first .nil).steps)

private theorem path : Compiler.BinderReadPath s1.net (.port 6 0) (.port 5 1) :=
  .via (id := 7) (by unfold Net.HasWire; decide +kernel) (.inl rfl) (by decide +kernel)
    (.direct (by unfold Net.HasWire; decide +kernel))

/-- Through an actual public prefix, the multiple-use wire remains a
corridor rather than a direct tether. Its old terminal fan now faces
an active pair. This does not fire or admit that pair under any oracle. -/
theorem actual_rerouted (R : Reader) :
    Trace (Fires R source) [f0,f1] s0 s2 ∧
    Compiler.BinderReadPath s2.net (.port 6 0) (.port 10 0) ∧
    ActiveAt nativeSignature s2.net 10 7 .dupPos .dupNeg := by
  have noFan {r f s} (edge : RefFire oracle r f s) (none_ : f.action.pairing = none) :
      Fires R source r f s :=
    SourceTableSemantics.of_justified edge (by intro _ h; rw [none_] at h; cases h)
  refine ⟨.cons (noFan first rfl) (.cons (noFan copy rfl) .nil),copy_path reg active path rfl,?_⟩
  have old : s1.net.HasWire (.port 7 0) (.port 5 1) := by unfold Net.HasWire; decide +kernel
  obtain ⟨v,_,wire,exposed⟩ := copy_exposes_fan reg active path (by unfold Net.HasWire; decide +kernel)
  have eq := Endpoint.port.inj (unique_mate reg.unique wire.symm old.symm)
  obtain rfl := eq.1
  exact exposed

open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
open NativeKeyedBodyHeads (Descends)
open FanContext (push)

private abbrev Key := Option LampingReadbackConstruction.ForkKey
private abbrev name : Key := labelKey s1 4 .dupNeg

private theorem old_prefix : Trace (RefFire oracle) [f0] s0 s1 := .cons first .nil

private theorem actual_front : labelKey s2 (s1.net.nextId+2) .dupPos = name := by
  apply NativeKeyedInputFanHistory.front_keys copy ⟨rfl,rfl⟩ _ false
  intro i tag present
  exact NativeKeyedFanControl.compiled_recorded closed old_prefix.steps present

private theorem old_terminal : NativeKeyedBinderLastWrite.Corridor s1.net (labelKey s1) name 5 (.port 6 0) none := by
  refine .via (n := 7) (b := false) (later := none) ?_ ?_ ?_
  · unfold Net.HasWire; decide +kernel
  · decide +kernel
  · exact .direct (by unfold Net.HasWire; decide +kernel)

/-- Despite its actual newly active fan meeting, the keyed reader on
this real installed path selects the right copied binder in both
branches. It does not execute or justify that active pair. -/
theorem actual_selected_binder (R : Reader) (b : Bool) (ctx : FanContext.Context Key)
    (env : List Nat) :
    Fires R source s1 f1 s2 ∧
    ∃ target next,
      Descends (rawMove s2.net (labelKey s2)) env (push name b ctx) (.port 6 0) env next target ∧
      (rawMove s2.net (labelKey s2) target next).1 = .binder (8+b.toNat) := by
  have wf := reference_compiled_wellFormed closed old_prefix.steps
  have selected : (none : Option Bool).or ((push name b ctx) name).head? = some b := by
    simp [push]
  refine ⟨SourceTableSemantics.of_justified copy ?_,?_⟩
  · intro _ allowed
    cases allowed
  · exact NativeCopiedBinderLeaf.installed_leaf wf active (NativeRetainedFanNames.retained_labelKeys copy)
      actual_front old_terminal rfl selected

/-- The physically installed branch reads the same lexical variable at
index zero under its chosen fresh owner. Its read is constructed from
the previous proof, independently of the still-pending fan meeting. -/
theorem actual_variable_read (R : Reader) (b : Bool) (ctx : FanContext.Context Key) :
    Fires R source s1 f1 s2 ∧ ∃ fuel,
      NativeBalancedFanRead.rawRead s2.net (labelKey s2) fuel [8+b.toNat]
        (push name b ctx) (.port 6 0) = some (.var 0) := by
  have wf := reference_compiled_wellFormed closed old_prefix.steps
  have selected : (none : Option Bool).or ((push name b ctx) name).head? = some b := by
    simp [push]
  have index : NativeBalancedFanRead.positions [5] 5 = [0] := by decide
  have fresh : s1.net.nextId+b.toNat ∉ ([5] : List Nat) := by cases b <;> decide +kernel
  obtain ⟨fuel,read⟩ := NativeCopiedBinderLeaf.read_leaf wf active
    (NativeRetainedFanNames.retained_labelKeys copy) actual_front old_terminal rfl selected index fresh
  refine ⟨SourceTableSemantics.of_justified copy ?_,fuel,?_⟩
  · intro _ allowed; cases allowed
  · cases b <;> exact read

end S8S10.PortOrigin.NativeCopiedBinderCorridor.Regression
