import S8S10.NativeKeyedFrontierUniqueness

namespace S8S10.PortOrigin.NativeKeyedCursorInverseRegression
open NativeKeyedBetaFrontier (SelectedAt addresses mem_addresses_iff)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove)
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

private def replay : Nat → Endpoint → FanContext.Context (Option LampingReadbackConstruction.ForkKey) →
    List Branch → Option (NativeKeyedCursorInverse.Cursor (Option LampingReadbackConstruction.ForkKey))
  | 0,_,_,_ => none
  | k+1,e,st,p =>
    if Readback.mate r2.net e = some (.port 8 2) then
      if p = [] then some (e,st) else none
    else
      match rawMove r2.net (labelKey r2) e st,p with
      | (.abstraction i,next),.body::p => replay k (.port i 2) next p
      | (.application f _,next),.fn::p => replay k f next p
      | (.application _ a,next),.arg::p => replay k a next p
      | (.follow d,next),p => replay k d next p
      | _,_ => none

private theorem replay_spec (w : replay fuel e st p = some (q,out)) :
    SelectedAt r2.net (labelKey r2) 8 fuel st e p out q := by
  induction fuel generalizing e st p with
  | zero => cases w
  | succ k ih =>
    by_cases hit : Readback.mate r2.net e = some (.port 8 2)
    · by_cases empty : p = []
      · subst p
        simp [replay,hit] at w
        obtain ⟨rfl,rfl⟩ := w
        exact .here hit
      · simp [replay,hit,empty] at w
    · obtain ⟨v,next,mv⟩ : ∃ v next, rawMove r2.net (labelKey r2) e st = (v,next) := ⟨_,_,rfl⟩
      cases v <;> cases p <;> simp [replay,hit,mv] at w
      all_goals try (exact SelectedAt.follow hit mv (ih w))
      all_goals
        rename_i hd tl
        cases hd <;> (dsimp at w; try contradiction)
        all_goals first
          | exact SelectedAt.body hit mv (ih w)
          | exact SelectedAt.fn hit mv (ih w)
          | exact SelectedAt.arg hit mv (ih w)

private def probe (p : List Branch) := do
  let c ← replay 32 (.pin 0) empty p
  let d ← NativeKeyedCursorInverse.predecessor r2.net (labelKey r2) c
  pure (c.1, d.1, c.2 (labelKey r2 15 .dupNeg))

/-- In this actual compiled read, the distinguishing fan is already at the
selected entrance. The two proof-side stack heads choose its two wires. -/
theorem actual_divergence :
    Readback.label r2.net 15 = some .dupNeg ∧
    labelKey r2 15 .dupNeg = some (.input (.site [.body,.fn] (.fork []))) ∧
    (probe left = some (.port 15 0,.port 12 2,[false]) ∧
    probe right = some (.port 15 0,.port 13 2,[true])) := by
  decide +kernel


end S8S10.PortOrigin.NativeKeyedCursorInverseRegression
