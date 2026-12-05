import S8S10.NativeLamFrontCopyWitness

/-! Fixed delta-K physical suffix. The constant oracle chooses ANN at
(10,15); no original public report is asserted. -/
namespace S8S10.PortOrigin.NativeLamRevisitPhysical
open NativeLamRequestRevisitWitness (s3 value)
open NativeLamFrontCopyWitness (s4 f3 fire3)

private def principalOnly : Wire → Bool
  | (.port _ 0, .port _ 0) => true
  | _ => false

theorem sole_wire :
    s3.net.wires.filter principalOnly = [(.port 6 0, .port 11 0)] ∨
    s3.net.wires.filter principalOnly = [(.port 11 0, .port 6 0)] := by decide +kernel

private theorem principal_mem {g : Net Tag} (w : (Endpoint.port i 0, Endpoint.port j 0) ∈ g.wires) :
    (Endpoint.port i 0, Endpoint.port j 0) ∈ g.wires.filter principalOnly :=
  List.mem_filter.mpr ⟨w, rfl⟩

theorem sole_pair (a : ActiveAt nativeSignature s3.net i j x y) :
    i = 6 ∧ j = 11 ∧ x = .lam ∧ y = .dupNeg := by
  have either : (i = 6 ∧ j = 11) ∨ (i = 11 ∧ j = 6) := by
    rcases a.2.2.2.2.2 with w | w
    all_goals
      have h := principal_mem w
      rcases sole_wire with h' | h'
      all_goals simp only [h', List.mem_singleton, Prod.mk.injEq, Endpoint.port.injEq, and_true] at h; rcases h with ⟨rfl,rfl⟩; simp
  have tag6 : ∀ z : Tag, (6,z) ∈ s3.net.nodes → z = .lam := by intro z; cases z <;> decide +kernel
  have tag11 : ∀ z : Tag, (11,z) ∈ s3.net.nodes → z = .dupNeg := by intro z; cases z <;> decide +kernel
  rcases either with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,tag6 _ a.2.1,tag11 _ a.2.2.1⟩
  · have h := tag11 _ a.2.1
    subst x
    cases a.2.2.2.1

private def ann : Oracle := fun _ _ _ => true
private def next (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf ann r i j a b :: r.past⟩
def s5 := next s4 10 15 .dupPos .dupNeg
def s6 := next s5 12 0 .lam .nfrcNeg
def s7 := next s6 9 17 .lam .nfrcNeg
def s8 := next s7 13 20 .lam .nfrcNeg
def s9 := next s8 14 7 .dupPos .eraNeg
def f4 := frameOf ann s4 10 15 .dupPos .dupNeg
theorem fire4 : RefFire ann s4 f4 s5 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
def f5 := frameOf ann s5 12 0 .lam .nfrcNeg
theorem fire5 : RefFire ann s5 f5 s6 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
def f6 := frameOf ann s6 9 17 .lam .nfrcNeg
theorem fire6 : RefFire ann s6 f6 s7 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
def f7 := frameOf ann s7 13 20 .lam .nfrcNeg
theorem fire7 : RefFire ann s7 f7 s8 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
def f8 := frameOf ann s8 14 7 .dupPos .eraNeg
theorem fire8 : RefFire ann s8 f8 s9 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
def s10 := next s9 16 24 .nfrcPos .eraNeg
def f9 := frameOf ann s9 16 24 .nfrcPos .eraNeg
theorem fire9 : RefFire ann s9 f9 s10 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
def s11 := next s10 19 23 .nfrcPos .nfrcNeg
def f10 := frameOf ann s10 19 23 .nfrcPos .nfrcNeg
theorem fire10 : RefFire ann s10 f10 s11 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
def s12 := next s11 22 25 .nfrcPos .eraNeg
def f11 := frameOf ann s11 22 25 .nfrcPos .eraNeg
theorem fire11 : RefFire ann s11 f11 s12 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem suffix : Schedule.Trace (RefFire ann) [f3,f4,f5,f6,f7,f8,f9,f10,f11] s3 s12 :=
  .cons fire3 (.cons fire4 (.cons fire5 (.cons fire6 (.cons fire7 (.cons fire8
    (.cons fire9 (.cons fire10 (.cons fire11 .nil))))))))

theorem no_active : NoActivePair nativeSignature s12.net := by
  have filtered : s12.net.wires.filter principalOnly = [] := by decide +kernel
  intro i j a b hit
  rcases hit.2.2.2.2.2 with w | w <;>
    have h := principal_mem w <;> simp [filtered] at h

theorem output : ReadsRoot s12.net value := ⟨4,by decide +kernel⟩


/-- No priority case applies if the proposed nonfront test rejects the
actual front request. The pair is nevertheless physically enabled. -/
theorem only_front {Nonfront : RefState → Nat → Prop} (reject : ¬ Nonfront s3 11)
    (hit : ActiveAt nativeSignature s3.net i j a b) :
    a = .lam ∧ b = .dupNeg ∧ ¬ Nonfront s3 j := by
  rcases sole_pair hit with ⟨_,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,reject⟩

/-- The exact tail has one and only one step needing a pairing report.
The physical tail does not itself prove that this report exists. -/
theorem suffix_pairings :
    [f3,f4,f5,f6,f7,f8,f9,f10,f11].map (fun f => f.action.pairing) =
      [none,some true,none,none,none,none,none,none,none] := rfl

end S8S10.PortOrigin.NativeLamRevisitPhysical
