import S8S10.NativeKeyedBetaDemandGateRegression
import S8S10.SourceTableSemanticsCore
import S8S10.NativeKeyedAdminEndpoint
import S8S10.NativeCheckpointFrames

/-! This named fixture extends the proven nonempty-operand case to an
ordinary halt. The native suffix is verified independently of public report
availability, and only its three selected bits are needed to lift the same
recorded schedule to the original public relation. -/
namespace S8S10.PortOrigin.NativeKeyedNonemptyHalt

open NativeKeyedCopiedOperand.Regression
open NativeRetainedFanNames (labelKey)
open Schedule (Trace Steps)
open SourceTableSemantics (Fires Justifies Reader)

private def oracle : Oracle :=
  fun r p n => decide (labelKey r p .dupPos = labelKey r n .dupNeg)

private def advance (r : RefState) (p n : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net p n a b ((nativeRhs (oracle r p n) a b).getD default),
    frameOf oracle r p n a b :: r.past⟩

private theorem genuine (live : ActiveAt nativeSignature r.net p n a b)
    (rhs : (nativeRhs (oracle r p n) a b).isSome = true) :
    RefFire oracle r (frameOf oracle r p n a b) (advance r p n a b) := by
  unfold advance
  cases answer : nativeRhs (oracle r p n) a b with
  | none => simp [answer] at rhs
  | some patch => exact RefFire.fire live answer

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def f4 := frameOf oracle r3 14 11 .dupPos .dupNeg
def r4 := advance r3 14 11 .dupPos .dupNeg
private theorem e4 : RefFire oracle r3 f4 r4 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)
theorem choice4 : f4.action.pairing = some false := by decide +kernel

def f5 := frameOf oracle r4 18 10 .dupPos .app
def r5 := advance r4 18 10 .dupPos .app
private theorem e5 : RefFire oracle r4 f5 r5 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f6 := frameOf oracle r5 23 15 .dupPos .dupNeg
def r6 := advance r5 23 15 .dupPos .dupNeg
private theorem e6 : RefFire oracle r5 f6 r6 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)
theorem choice6 : f6.action.pairing = some true := by decide +kernel

def f7 := frameOf oracle r6 19 22 .dupPos .dupNeg
def r7 := advance r6 19 22 .dupPos .dupNeg
private theorem e7 : RefFire oracle r6 f7 r7 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)
theorem choice7 : f7.action.pairing = some true := by decide +kernel

def f8 := frameOf oracle r7 1 0 .lam .nfrcNeg
def r8 := advance r7 1 0 .lam .nfrcNeg
private theorem e8 : RefFire oracle r7 f8 r8 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f9 := frameOf oracle r8 23 5 .nfrcPos .app
def r9 := advance r8 23 5 .nfrcPos .app
private theorem e9 : RefFire oracle r8 f9 r9 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f10 := frameOf oracle r9 27 4 .nfrcPos .app
def r10 := advance r9 27 4 .nfrcPos .app
private theorem e10 : RefFire oracle r9 f10 r10 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f11 := frameOf oracle r10 30 24 .nfrcPos .nfrcNeg
def r11 := advance r10 30 24 .nfrcPos .nfrcNeg
private theorem e11 : RefFire oracle r10 f11 r11 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f12 := frameOf oracle r11 13 29 .lam .nfrcNeg
def r12 := advance r11 13 29 .lam .nfrcNeg
private theorem e12 : RefFire oracle r11 f12 r12 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f13 := frameOf oracle r12 31 17 .nfrcPos .dupNeg
def r13 := advance r12 31 17 .nfrcPos .dupNeg
private theorem e13 : RefFire oracle r12 f13 r13 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f14 := frameOf oracle r13 33 21 .nfrcPos .app
def r14 := advance r13 33 21 .nfrcPos .app
private theorem e14 : RefFire oracle r13 f14 r14 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f15 := frameOf oracle r14 38 32 .nfrcPos .nfrcNeg
def r15 := advance r14 38 32 .nfrcPos .nfrcNeg
private theorem e15 : RefFire oracle r14 f15 r15 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f16 := frameOf oracle r15 34 37 .nfrcPos .nfrcNeg
def r16 := advance r15 34 37 .nfrcPos .nfrcNeg
private theorem e16 : RefFire oracle r15 f16 r16 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f17 := frameOf oracle r16 12 26 .lam .nfrcNeg
def r17 := advance r16 12 26 .lam .nfrcNeg
private theorem e17 : RefFire oracle r16 f17 r17 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f18 := frameOf oracle r17 38 16 .nfrcPos .dupNeg
def r18 := advance r17 38 16 .nfrcPos .dupNeg
private theorem e18 : RefFire oracle r17 f18 r18 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f19 := frameOf oracle r18 40 20 .nfrcPos .app
def r19 := advance r18 40 20 .nfrcPos .app
private theorem e19 : RefFire oracle r18 f19 r19 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f20 := frameOf oracle r19 45 39 .nfrcPos .nfrcNeg
def r20 := advance r19 45 39 .nfrcPos .nfrcNeg
private theorem e20 : RefFire oracle r19 f20 r20 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

def f21 := frameOf oracle r20 41 44 .nfrcPos .nfrcNeg
def r21 := advance r20 41 44 .nfrcPos .nfrcNeg
private theorem e21 : RefFire oracle r20 f21 r21 :=
  genuine (by unfold ActiveAt Net.HasWire; decide +kernel) (by decide +kernel)

abbrev final := r21
def suffix : List Frame := [f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21]

theorem native_suffix : Trace (RefFire oracle) suffix r3 final :=
  .cons e4 (.cons e5 (.cons e6 (.cons e7 (.cons e8 (.cons e9 (.cons e10 (.cons e11 (.cons e12 (.cons e13 (.cons e14 (.cons e15 (.cons e16 (.cons e17 (.cons e18 (.cons e19 (.cons e20 (.cons e21 (.nil))))))))))))))))))

def target : Term := .lam (.app (.app (.var 0) (.lam (.app (.var 0) (.var 0))))
    (.lam (.app (.var 0) (.var 0))))

theorem ordinary : ReadsRoot final.net target := ⟨32, by decide +kernel⟩

private theorem no_wire : ∀ w ∈ final.net.wires, ∀ p n, w ≠ (.port p 0,.port n 0) := by
  intro w hw p n
  change w ∈ _ at hw
  revert hw
  change w ∈ [(.port 42 2,.port 43 1),(.port 43 2,.port 37 2),
    (.port 42 1,.port 43 0),(.port 37 1,.port 42 0),(.port 25 1,.port 37 0),
    (.port 35 2,.port 36 1),(.port 36 2,.port 30 2),(.port 35 1,.port 36 0),
    (.port 30 1,.port 35 0),(.port 28 1,.port 30 0),(.port 28 2,.port 22 2),
    (.port 25 2,.port 28 0),(.port 22 1,.port 25 0),(.pin 0,.port 22 0)] → _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro hw eq
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases eq

theorem all_stopped : NoActivePair nativeSignature final.net := by
  intro p n a b live
  have w := live.2.2.2.2.2
  unfold Net.HasWire at w
  rcases w with l|r
  · exact no_wire _ l p n rfl
  · exact no_wire _ r n p rfl

structure NamedReports (R : Reader) : Prop where
  cross : Justifies R source r3 14 11 false
  left : Justifies R source r5 23 15 true
  right : Justifies R source r6 19 22 true

private theorem lift_step (fire : RefFire o r f s)
    (haveIt : ∀ {bit}, f.action.pairing = some bit → Justifies R source r f.positiveId f.negativeId bit) :
    Fires R source r f s := SourceTableSemantics.of_justified fire (fun _ eq => haveIt eq)

private theorem nonfan (fire : RefFire o r f s) (none_ : f.action.pairing = none) :
    Fires R source r f s := by
  apply lift_step fire
  intro _ eq
  rw [none_] at eq
  cases eq

theorem public_suffix (named : NamedReports R) : Trace (Fires R source) suffix r3 final := by
  refine .cons (lift_step e4 ?_) ?_
  · intro _ held
    have eq := Option.some.inj (choice4.symm.trans held)
    exact eq ▸ named.cross
  refine .cons (nonfan e5 rfl) ?_
  refine .cons (lift_step e6 ?_) ?_
  · intro _ held
    have eq := Option.some.inj (choice6.symm.trans held)
    exact eq ▸ named.left
  refine .cons (lift_step e7 ?_) ?_
  · intro _ held
    have eq := Option.some.inj (choice7.symm.trans held)
    exact eq ▸ named.right
  refine .cons (nonfan e8 rfl) ?_
  refine .cons (nonfan e9 rfl) ?_
  refine .cons (nonfan e10 rfl) ?_
  refine .cons (nonfan e11 rfl) ?_
  refine .cons (nonfan e12 rfl) ?_
  refine .cons (nonfan e13 rfl) ?_
  refine .cons (nonfan e14 rfl) ?_
  refine .cons (nonfan e15 rfl) ?_
  refine .cons (nonfan e16 rfl) ?_
  refine .cons (nonfan e17 rfl) ?_
  refine .cons (nonfan e18 rfl) ?_
  refine .cons (nonfan e19 rfl) ?_
  refine .cons (nonfan e20 rfl) ?_
  refine .cons (nonfan e21 rfl) ?_
  exact .nil

theorem public_run (named : NamedReports R) :
    Trace (Fires R source) ([f0,f1,f2] ++ suffix) r0 final :=
  Trace.append (Trace.cons (nonfan fire0 rfl) (.cons (nonfan fire1 rfl) (.cons (nonfan fire2 rfl) .nil)))
    (public_suffix named)

/-- Literal source contractions, not a claim about which pairing reports exist. -/
theorem three_source : Steps Term.Beta 3 source target := by
  let simple := Term.lam (.app (.var 0) (.var 0))
  let mid := Term.lam (.app (.app (.var 0) simple) argument)
  have first : Term.Beta afterOuter mid := .body (.fn (.arg (.body (.contract _ _))))
  have second : Term.Beta mid target := .body (.arg (.body (.contract _ _)))
  exact .cons source_beta (.cons first (.cons second .nil))

/-- The exact same graph is a public halt whenever the three original
reports are supplied. Absence of further work is proven for the entire net,
not just the root component or the keyed observer. -/
theorem public_terminal (R : Reader) : Schedule.Terminal
    (Schedule.Unlabelled (Fires R source)) final := by
  rintro z ⟨f,edge⟩
  obtain ⟨bit,fire⟩ := edge.1
  exact (ref_terminal_iff (fun _ _ _ => bit) final).mpr all_stopped z ⟨f,fire⟩

/-- The actual second frame copies a lambda inside the root component
strictly after the first physical beta. Hence the old coverage flag is
false, regardless of the appended suffix's further work. -/
theorem outside_old_coverage : NativeCheckpointCoverage.covered ([f0,f1,f2] ++ suffix) = false := by
  apply (NativeCheckpointCoverage.uncovered_iff _).mpr
  refine ⟨[], f0, [], f1, [f2] ++ suffix, rfl, rfl, ?_, .inl rfl⟩
  decide +kernel

theorem public_uncovered_conversion (named : NamedReports R) :
    Trace (Fires R source) ([f0,f1,f2] ++ suffix) r0 final ∧
      NoActivePair nativeSignature final.net ∧
      NativeCheckpointCoverage.covered ([f0,f1,f2] ++ suffix) = false ∧
      ∀ {v}, ReadsRoot final.net v → Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  refine ⟨public_run named,all_stopped,outside_old_coverage,?_⟩
  intro v seen
  have same := ReadsRoot.unique ordinary seen
  simpa only [same] using NativeKeyedAdminEndpoint.quotient three_source

/-- Keep the earlier public-halt result available with its original
tuple. Clients needing the exact task-② coverage flag use
`public_uncovered_conversion` instead. -/
theorem public_halt_conversion (named : NamedReports R) :
    Trace (Fires R source) ([f0,f1,f2] ++ suffix) r0 final ∧
      Schedule.Terminal (Schedule.Unlabelled (Fires R source)) final ∧
      ∀ {v}, ReadsRoot final.net v → Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  obtain ⟨run,_,_,convert⟩ := public_uncovered_conversion named
  exact ⟨run,public_terminal R,convert⟩

end S8S10.PortOrigin.NativeKeyedNonemptyHalt
