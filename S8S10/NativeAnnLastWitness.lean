import S8S10.DemandTransparentRead
import S8S10.Machine

namespace S8S10.PortOrigin.NativeAnnLastWitness

/-- One fixed oracle for this finite experiment, not a public pairing rule. -/
def oracle : Oracle := fun _ _ _ => true
def source : Term := .lam (.lam (.lam (.app
  (.lam (.app (.app (.var 3) (.app (.var 0) (.var 2))) (.app (.var 0) (.var 1))))
  (.lam (.var 0)))))
def target : Term := .lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))))
def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 : RefState := ⟨compileRoot (fun _ => true) source, []⟩
def f0 := frameOf oracle s0 5 4 .lam .app
def s1 := advance s0 5 4 .lam .app
def f1 := frameOf oracle s1 11 10 .lam .dupNeg
def s2 := advance s1 11 10 .lam .dupNeg
def f2 := frameOf oracle s2 12 8 .lam .app
def s3 := advance s2 12 8 .lam .app
def f3 := frameOf oracle s3 13 9 .lam .app
def s4 := advance s3 13 9 .lam .app
def f4 := frameOf oracle s4 14 15 .dupPos .dupNeg
def s5 := advance s4 14 15 .dupPos .dupNeg

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]

theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire3 : RefFire oracle s3 f3 s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire4 : RefFire oracle s4 f4 s5 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem trace : Schedule.Trace (RefFire oracle) [f0,f1,f2,f3,f4] s0 s5 :=
  .cons fire0 (.cons fire1 (.cons fire2 (.cons fire3 (.cons fire4 .nil))))

theorem final_syntax_read : Readback.readAt s5.net 8 [] (.port 0 0) = some target := by
  decide +kernel
theorem final_root_read : DemandTransparentRead.readAt s5.net 9 [] (.pin 0) = some target := by
  decide +kernel

/-- A finite route to a stuck view implies failure for every fuel and stack. -/
inductive Blocked (v : Endpoint → Readback.View) : Endpoint → Prop where
  | stuck (h : v e = .stuck) : Blocked v e
  | abstraction (h : v e = .abstraction n) (next : Blocked v (.port n 2)) : Blocked v e
  | left (h : v e = .application f a) (next : Blocked v f) : Blocked v e
  | right (h : v e = .application f a) (next : Blocked v a) : Blocked v e
  | follow (h : v e = .follow q) (next : Blocked v q) : Blocked v e

theorem Blocked.ordinary (h : Blocked (Readback.view g) e) (fuel : Nat) (env : List Nat) :
    Readback.readAt g fuel env e = none := by
  induction h generalizing fuel env with
  | stuck h => cases fuel <;> simp [Readback.readAt,h]
  | abstraction h _ ih => cases fuel <;> simp [Readback.readAt,h,ih]
  | left h _ ih => cases fuel <;> simp [Readback.readAt,h,ih]
  | right h _ ih =>
    cases fuel with
    | zero => rfl
    | succ k => simp only [Readback.readAt,h]; cases Readback.readAt g k env _ <;> simp [ih]
  | follow h _ ih => cases fuel <;> simp [Readback.readAt,h,ih]

theorem Blocked.transparent (h : Blocked (DemandTransparentRead.view g) e) (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt g fuel env e = none := by
  induction h generalizing fuel env with
  | stuck h => cases fuel <;> simp [DemandTransparentRead.readAt,h]
  | abstraction h _ ih => cases fuel <;> simp [DemandTransparentRead.readAt,h,ih]
  | left h _ ih => cases fuel <;> simp [DemandTransparentRead.readAt,h,ih]
  | right h _ ih =>
    cases fuel with
    | zero => rfl
    | succ k => simp only [DemandTransparentRead.readAt,h]; cases DemandTransparentRead.readAt g k env _ <;> simp [ih]
  | follow h _ ih => cases fuel <;> simp [DemandTransparentRead.readAt,h,ih]

inductive Phase where | copied | leftBeta | bothBetas deriving DecidableEq
def waiting : Phase → RefState | .copied => s2 | .leftBeta => s3 | .bothBetas => s4

private theorem obstruction (phase : Phase) (transparent : Bool) :
    Blocked (if transparent then DemandTransparentRead.view (waiting phase).net
      else Readback.view (waiting phase).net) (.port 0 0) := by
  cases phase <;> cases transparent
  all_goals first
    | exact .abstraction rfl (.abstraction rfl (.abstraction rfl
        (.left rfl (.right rfl (.left rfl (.abstraction rfl (.follow rfl (.stuck rfl))))))))
    | exact .abstraction rfl (.abstraction rfl (.abstraction rfl
        (.left rfl (.right rfl (.follow rfl (.stuck rfl))))))

/-- Not a bounded probe: all three intermediate graphs fail for every fuel. -/
theorem unreadable_syntax (phase : Phase) (fuel : Nat) (env : List Nat) :
    Readback.readAt (waiting phase).net fuel env (.port 0 0) = none :=
  (obstruction phase false).ordinary fuel env

theorem unreadable_root (phase : Phase) (fuel : Nat) (env : List Nat) :
    DemandTransparentRead.readAt (waiting phase).net fuel env (.pin 0) = none := by
  have wrapper : DemandTransparentRead.view (waiting phase).net (.pin 0) = .follow (.port 0 0) := by
    cases phase <;> rfl
  exact (Blocked.follow wrapper (obstruction phase true)).transparent fuel env

/-- The positive fan principal is the concrete obstruction in every waiting graph. -/
theorem obstructing_principal (phase : Phase) :
    Readback.mate (waiting phase).net (.port 15 0) = some (.port 14 0) ∧
    Readback.label (waiting phase).net 14 = some .dupPos := by cases phase <;> decide +kernel

/-- Ordinary readback does not skip the permanent demand wrapper, even at the end. -/
theorem ordinary_public_pin (fuel : Nat) : Readback.readAt s5.net fuel [] (.pin 0) = none := by
  cases fuel <;> rfl

/-- Before ANN, all four auxiliary neighbours are external and direct. -/
theorem ann_external_wires :
    s4.net.HasWire (.port 14 1) (.port 2 1) ∧
    s4.net.HasWire (.port 14 2) (.port 3 1) ∧
    s4.net.HasWire (.port 15 1) (.port 7 1) ∧
    s4.net.HasWire (.port 15 2) (.port 6 1) := by unfold Net.HasWire; decide +kernel

theorem ann_installed_wires :
    s5.net.HasWire (.port 2 1) (.port 7 1) ∧
    s5.net.HasWire (.port 3 1) (.port 6 1) := by unfold Net.HasWire; decide +kernel

def afterFirstSource : Term := .lam (.lam (.lam
  (.app (.app (.var 2) (.app (.lam (.var 0)) (.var 1))) (.app (.lam (.var 0)) (.var 0)))))
def afterLeftSource : Term := .lam (.lam (.lam
  (.app (.app (.var 2) (.var 1)) (.app (.lam (.var 0)) (.var 0)))))

theorem source_first : Term.Beta source afterFirstSource := by
  exact .body (.body (.body (.contract _ _)))

theorem source_left : Term.Beta afterFirstSource afterLeftSource := by
  exact .body (.body (.body (.fn (.arg (.contract (.var 0) (.var 1))))))

theorem source_right : Term.Beta afterLeftSource target := by
  exact .body (.body (.body (.arg (.contract (.var 0) (.var 0)))))

theorem source_steps : Schedule.Steps Term.Beta 3 source target :=
  .cons source_first (.cons source_left (.cons source_right .nil))

end S8S10.PortOrigin.NativeAnnLastWitness
