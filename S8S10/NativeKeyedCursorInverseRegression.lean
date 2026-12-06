import S8S10.NativeKeyedFrontierUniqueness

namespace S8S10.PortOrigin.NativeKeyedCursorInverseRegression
open NativeKeyedBetaFrontier (SelectedAt addresses mem_addresses_iff)
open NativeRetainedFanNames (labelKey)
open Schedule (Trace)

-- The compiled all-APP affine-scope example. No fan/fan choice is used
-- before these two selected reads.
private def argument : Term := .lam (.app (.lam (.lam (.var 1))) (.var 0))
private def source : Term := .lam (.app (.lam (.app (.app (.var 1) (.var 0)) (.var 0))) argument)
private def oracle : Oracle := fun _ _ _ => true
private def next (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
private def r0 := refInit (fun _ => true) source
private def f0 := frameOf oracle r0 3 2 .lam .app
private def r1 := next r0 3 2 .lam .app
private def f1 := frameOf oracle r1 7 6 .lam .dupNeg
private def r2 := next r1 7 6 .lam .dupNeg

private theorem fire0 : RefFire oracle r0 f0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire1 : RefFire oracle r1 f1 r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

private abbrev left : List Branch := [.body,.fn,.arg,.body]
private abbrev right : List Branch := [.body,.arg,.body]
private abbrev empty : FanContext.Context (Option LampingReadbackConstruction.ForkKey) := fun _ => []

/-- There is no way to distinguish these two actual old syntax visits by
their endpoint alone: the actual selected port is the same. -/
theorem two_contexts :
    ∃ e l r, SelectedAt r2.net (labelKey r2) 8 32 empty (.pin 0) left l e ∧
      SelectedAt r2.net (labelKey r2) 8 32 empty (.pin 0) right r e ∧ ∃ k, l k ≠ r k := by
  have closed : source.Closed := by simp [source,argument,Term.Closed,Term.Scoped]
  have trace : Trace (RefFire oracle) [f0,f1] r0 r2 := .cons fire0 (.cons fire1 .nil)
  have reg := FanNativeWires.Regular.of_wellFormed (reference_compiled_wellFormed closed trace.steps)
  have paths : addresses r2.net (labelKey r2) 8 32 empty (.pin 0) = [left,right] := by decide +kernel
  obtain ⟨cl,el,lv⟩ := mem_addresses_iff.mp (show left ∈ addresses r2.net (labelKey r2) 8 32 empty (.pin 0) from by rw [paths]; simp)
  obtain ⟨cr,er,rv⟩ := mem_addresses_iff.mp (show right ∈ addresses r2.net (labelKey r2) 8 32 empty (.pin 0) from by rw [paths]; simp)
  have same := Option.some.inj
    ((ReadbackSockets.mate_of_wire reg (PassiveReadNormal.mate_wire lv.mate).symm).symm.trans
      (ReadbackSockets.mate_of_wire reg (PassiveReadNormal.mate_wire rv.mate).symm))
  subst er
  exact ⟨el,cl,cr,lv,rv,NativeKeyedFrontierUniqueness.selected_stack_ne reg lv rv (by decide)⟩

end S8S10.PortOrigin.NativeKeyedCursorInverseRegression
