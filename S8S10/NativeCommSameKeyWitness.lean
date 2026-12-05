import S8S10.NativeAnnLastWitness
import S8S10.NativeKeyedReadCore
import S8S10.NativeRetainedFanNamesCore

/-! One fixed compiled prefix, with actual public recovered keys. This is a
counterexample to deriving distinctness from native reachability alone. The
alternative COMM uses an explicit oracle; NO public report permission is claimed. -/
namespace S8S10.PortOrigin.NativeCommSameKeyWitness
open NativeAnnLastWitness (source target s0 s1 s2 s3 s4 f0 f1 f2 f3)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (fork ForkKey)

def oracle : Oracle := fun _ p n => !(p == 14 && n == 15)
def frame := frameOf oracle s4 14 15 .dupPos .dupNeg
def after : RefState :=
  ⟨contract nativeSignature s4.net 14 15 .dupPos .dupNeg
    ((nativeRhs false .dupPos .dupNeg).getD default), frame :: s4.past⟩
def key : ForkKey := .input (.site [.body,.body,.body,.fn] (.fork []))

theorem compiled_prefix : Schedule.Steps (RefStep oracle) 4 s0 s4 := by
  have e0 : RefFire oracle s0 f0 s1 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have e1 : RefFire oracle s1 f1 s2 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have e2 : RefFire oracle s2 f2 s3 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have e3 : RefFire oracle s3 f3 s4 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  exact .cons ⟨_,e0⟩ (.cons ⟨_,e1⟩ (.cons ⟨_,e2⟩ (.cons ⟨_,e3⟩ .nil)))

theorem comm_fire : RefFire oracle s4 frame after := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem compiled_comm : source.Closed ∧
    Schedule.Steps (RefStep oracle) 5 (refInit (fun _ => true) source) after ∧
    frame.action = actionOf .dupPos .dupNeg false :=
  ⟨NativeAnnLastWitness.closed,compiled_prefix.snoc ⟨_,comm_fire⟩,rfl⟩

/-- These are the public producer records, not the old Unit fixture key. -/
theorem same_front_keys :
    (record s4 14 .dupPos).bind fork = some (key,true) ∧
    (record s4 15 .dupNeg).bind fork = some (key,true) := by decide +kernel

/-- Equality of the folded key here is NOT equality of full producer trees. -/
theorem different_producers : record s4 14 .dupPos ≠ record s4 15 .dupNeg := by decide +kernel

theorem before_read : NativeBalancedFanRead.rawRead s4.net (labelKey s4) 30 []
    (fun _ => []) (.pin 0) = some target := by decide +kernel

theorem after_probe : NativeBalancedFanRead.rawRead after.net (labelKey after) 30 []
    (fun _ => []) (.pin 0) = none := by decide +kernel

theorem well_formed : s4.net.WellFormed nativeSignature [.neg] ∧
    after.net.WellFormed nativeSignature [.neg] := by decide +kernel

/-- The actual grid column, actual reconstructed key, and actual empty-stack
reader action witnessing the new blockage. -/
theorem blocked_column : after.net.HasWire (.port 6 1) (.port 19 0) ∧
    labelKey after 19 .dupPos = some key ∧
    (NativeBalancedFanRead.rawMove after.net (labelKey after) (.port 6 1) (fun _ => [])).1 = .stuck := by
  constructor
  · unfold Net.HasWire; decide +kernel
  · constructor
    · decide +kernel
    · rfl

/-- The alternate COMM really destroys finite keyed root readability, not
just a chosen fuel bound. Its fresh positive column is entered with an empty
key stack at the second application argument. This is NOT a public-rule run. -/
theorem after_unreadable (fuel : Nat) : NativeBalancedFanRead.rawRead after.net (labelKey after) fuel []
    (fun _ => []) (.pin 0) = none := by
  have dead (k : Nat) (env : List Nat) :
      NativeBalancedFanRead.rawRead after.net (labelKey after) k env (fun _ => []) (.port 6 1) = none := by
    cases k <;> rfl
  rcases fuel with _ | (_ | (_ | (_ | (_ | fuel)))) <;> try rfl
  change ((((NativeBalancedFanRead.rawRead after.net (labelKey after) fuel [3,2,1] (fun _ => []) (.port 6 0)).bind
    (fun fn => (NativeBalancedFanRead.rawRead after.net (labelKey after) fuel [3,2,1] (fun _ => []) (.port 6 1)).map
      (Term.app fn))).map Term.lam).map Term.lam).map Term.lam = none
  rw [dead]
  simp

theorem finite_read_failure :
    (∃ fuel, NativeBalancedFanRead.rawRead s4.net (labelKey s4) fuel [] (fun _ => []) (.pin 0) = some target) ∧
    ¬ ∃ fuel, NativeBalancedFanRead.rawRead after.net (labelKey after) fuel [] (fun _ => []) (.pin 0) = some target := by
  refine ⟨⟨30,before_read⟩,?_⟩
  rintro ⟨fuel,hit⟩
  rw [after_unreadable] at hit
  cases hit

end S8S10.PortOrigin.NativeCommSameKeyWitness
