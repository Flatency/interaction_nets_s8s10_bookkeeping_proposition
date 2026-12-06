import S8S10.FixedReference
import S8S10.Readback

/-! An all-APP shared beta under a retained binder and a concrete terminal
route. The single ANN is initially only a native patch choice. -/
open S8S10
namespace S8S10.PortOrigin.AffineScopePhysical
def argument : Term := .lam (.app (.lam (.lam (.var 1))) (.var 0))
def source : Term := .lam (.app (.lam (.app (.app (.var 1) (.var 0)) (.var 0))) argument)
def placement : Placement := fun _ => true
def oracle : Oracle := fun _ _ _ => true
def next (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 := refInit placement source
def f1 := frameOf oracle s0 3 2 .lam .app
def s1 := next s0 3 2 .lam .app
theorem fire1 : RefFire oracle s0 f1 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f2 := frameOf oracle s1 7 6 .lam .dupNeg
def s2 := next s1 7 6 .lam .dupNeg
theorem fire2 : RefFire oracle s1 f2 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f3 := frameOf oracle s2 9 8 .lam .app
def s3 := next s2 9 8 .lam .app
theorem fire3 : RefFire oracle s2 f3 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f4 := frameOf oracle s3 10 (s1.net.nextId + 3) .lam .dupNeg
def s4 := next s3 10 (s1.net.nextId + 3) .lam .dupNeg
theorem fire4 : RefFire oracle s3 f4 s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f5 := frameOf oracle s4 (s1.net.nextId + 2) (s3.net.nextId + 3) .dupPos .dupNeg
def s5 := next s4 (s1.net.nextId + 2) (s3.net.nextId + 3) .dupPos .dupNeg
theorem fire5 : RefFire oracle s4 f5 s5 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f6 := frameOf oracle s5 (s3.net.nextId + 2) 11 .dupPos .eraNeg
def s6 := next s5 (s3.net.nextId + 2) 11 .dupPos .eraNeg
theorem fire6 : RefFire oracle s5 f6 s6 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f7 := frameOf oracle s6 1 0 .lam .nfrcNeg
def s7 := next s6 1 0 .lam .nfrcNeg
theorem fire7 : RefFire oracle s6 f7 s7 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f8 := frameOf oracle s7 (s6.net.nextId + 1) 5 .nfrcPos .app
def s8 := next s7 (s6.net.nextId + 1) 5 .nfrcPos .app
theorem fire8 : RefFire oracle s7 f8 s8 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f9 := frameOf oracle s8 (s1.net.nextId + 0) (s7.net.nextId + 1) .lam .nfrcNeg
def s9 := next s8 (s1.net.nextId + 0) (s7.net.nextId + 1) .lam .nfrcNeg
theorem fire9 : RefFire oracle s8 f9 s9 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f10 := frameOf oracle s9 (s3.net.nextId + 0) (s8.net.nextId + 2) .lam .nfrcNeg
def s10 := next s9 (s3.net.nextId + 0) (s8.net.nextId + 2) .lam .nfrcNeg
theorem fire10 : RefFire oracle s9 f10 s10 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f11 := frameOf oracle s10 (s7.net.nextId + 2) 4 .nfrcPos .app
def s11 := next s10 (s7.net.nextId + 2) 4 .nfrcPos .app
theorem fire11 : RefFire oracle s10 f11 s11 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f12 := frameOf oracle s11 (s1.net.nextId + 1) (s10.net.nextId + 1) .lam .nfrcNeg
def s12 := next s11 (s1.net.nextId + 1) (s10.net.nextId + 1) .lam .nfrcNeg
theorem fire12 : RefFire oracle s11 f12 s12 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f13 := frameOf oracle s12 (s3.net.nextId + 1) (s11.net.nextId + 2) .lam .nfrcNeg
def s13 := next s12 (s3.net.nextId + 1) (s11.net.nextId + 2) .lam .nfrcNeg
theorem fire13 : RefFire oracle s12 f13 s13 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f14 := frameOf oracle s13 (s8.net.nextId + 1) (s9.net.nextId + 2) .nfrcPos .nfrcNeg
def s14 := next s13 (s8.net.nextId + 1) (s9.net.nextId + 2) .nfrcPos .nfrcNeg
theorem fire14 : RefFire oracle s13 f14 s14 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f15 := frameOf oracle s14 (s9.net.nextId + 1) (s5.net.nextId + 0) .nfrcPos .eraNeg
def s15 := next s14 (s9.net.nextId + 1) (s5.net.nextId + 0) .nfrcPos .eraNeg
theorem fire15 : RefFire oracle s14 f15 s15 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f16 := frameOf oracle s15 (s10.net.nextId + 2) (s6.net.nextId + 2) .nfrcPos .nfrcNeg
def s16 := next s15 (s10.net.nextId + 2) (s6.net.nextId + 2) .nfrcPos .nfrcNeg
theorem fire16 : RefFire oracle s15 f16 s16 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f17 := frameOf oracle s16 (s11.net.nextId + 1) (s12.net.nextId + 2) .nfrcPos .nfrcNeg
def s17 := next s16 (s11.net.nextId + 1) (s12.net.nextId + 2) .nfrcPos .nfrcNeg
theorem fire17 : RefFire oracle s16 f17 s17 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def f18 := frameOf oracle s17 (s12.net.nextId + 1) (s5.net.nextId + 1) .nfrcPos .eraNeg
def s18 := next s17 (s12.net.nextId + 1) (s5.net.nextId + 1) .nfrcPos .eraNeg
theorem fire18 : RefFire oracle s17 f18 s18 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def normalArg : Term := .lam (.lam (.var 1))
def value : Term := .lam (.app (.app (.var 0) normalArg) normalArg)
def middle : Term := .lam (.app (.app (.var 0) argument) argument)
def half : Term := .lam (.app (.app (.var 0) normalArg) argument)

theorem closed : source.Closed := by simp [source,argument,Term.Closed,Term.Scoped]

theorem source_path : Schedule.Steps Term.Beta 3 source value := by
  have inner : Term.Beta argument normalArg :=
    .body (.contract (.lam (.var 1)) (.var 0))
  have outer : Term.Beta source middle :=
    .body (.contract (.app (.app (.var 1) (.var 0)) (.var 0)) argument)
  have left : Term.Beta middle half := .body (.fn (.arg inner))
  have right : Term.Beta half value := .body (.arg inner)
  exact .cons outer (.cons left (.cons right .nil))

private def principalOnly : Wire → Bool
  | (.port _ 0, .port _ 0) => true
  | _ => false

theorem no_active : NoActivePair nativeSignature s18.net := by
  have filtered : s18.net.wires.filter principalOnly = [] := by decide +kernel
  intro i j a b hit
  rcases hit.2.2.2.2.2 with w | w
  all_goals
    have h := List.mem_filter.mpr ⟨w, (rfl : principalOnly _ = true)⟩
    simp [filtered] at h

theorem output : ReadsRoot s18.net value := ⟨16,by decide +kernel⟩

def frames := [f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18]

theorem one_pairing :
    frames.map (fun f => f.action.pairing) =
      [none,none,none,none,some true,none,none,none,none,
       none,none,none,none,none,none,none,none,none] := rfl


theorem ordinary_sound (seen : ReadsRoot s18.net v) :
    Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  rw [← ReadsRoot.unique output seen]
  have sound : ∀ {a b n}, Schedule.Steps Term.Beta n a b → Quot.mk Term.Beta a = Quot.mk Term.Beta b := by
    intro a b n walk
    induction walk with
    | nil => rfl
    | cons one _ ih => exact (Quot.sound one).trans ih
  exact sound source_path

end S8S10.PortOrigin.AffineScopePhysical
