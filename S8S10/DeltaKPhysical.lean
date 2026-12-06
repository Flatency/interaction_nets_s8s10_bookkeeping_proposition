import S8S10.FixedReference
import S8S10.Readback

/-! Physical delta-K replay. No report is needed before (10,15). For
the physical suffix, that active pair is assigned ANN; source admission
is separate. -/
namespace S8S10.PortOrigin.DeltaKPhysical

private def k : Term := .lam (.lam (.var 1))
def source : Term := .app (.lam (.app (.var 0) (.var 0))) k
def value : Term := .lam (.lam (.lam (.var 1)))
def placement : Placement := fun _ => true
def ann : Oracle := fun _ _ _ => true

theorem closed : source.Closed := by simp [source,k,Term.Closed,Term.Scoped]
theorem source_path : Schedule.Steps Term.Beta 2 source value := by
  have outer : Term.Beta source (.app k k) :=
    Term.Beta.contract (.app (.var 0) (.var 0)) k
  have inner : Term.Beta (.app k k) value := Term.Beta.contract (.lam (.var 1)) k
  exact .cons outer (.cons inner .nil)

def next (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf ann r i j a b :: r.past⟩

def s0 := refInit placement source
def s1 := next s0 2 1 .lam .app
def f0 := frameOf ann s0 2 1 .lam .app
theorem fire0 : RefFire ann s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def s2 := next s1 5 4 .lam .dupNeg
def f1 := frameOf ann s1 5 4 .lam .dupNeg
theorem fire1 : RefFire ann s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def s3 := next s2 8 3 .lam .app
def f2 := frameOf ann s2 8 3 .lam .app
theorem fire2 : RefFire ann s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

def s4 := next s3 6 11 .lam .dupNeg
def f3 := frameOf ann s3 6 11 .lam .dupNeg
theorem fire3 : RefFire ann s3 f3 s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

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

end S8S10.PortOrigin.DeltaKPhysical
