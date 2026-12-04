import S8S10.NativeAnnGeneralBetaExchange
import S8S10.NativeAnnBetaExchangeWitness

/-! Reuse the existing real trajectory through the unrestricted APP-beta
interface; no branch-identity certificate is passed to the bridge. -/
namespace S8S10.PortOrigin.NativeAnnGeneralBetaWitness
open NativeAnnLastWitness NativeAnnBetaExchangeWitness
open NativeAnnBetaExchange (ann)

private theorem actual_trace : Schedule.Trace (RefFire (Lineage.oracle input)) [f2,f3] s2 s4 := by
  have first : RefFire (Lineage.oracle input) s2 f2 s3 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have second : RefFire (Lineage.oracle input) s3 f3 s4 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  exact .cons first (.cons second .nil)

theorem inferred : ∃ (counts : List Nat) (w : Term), counts.length = 2 ∧
    Schedule.Steps Term.Beta counts.sum afterFirstSource w ∧ DemandTransparentRead.ReadsRoot s5.net w := by
  have only : NativeAnnGeneralBetaExchange.OnlyBeta [f2,f3] := by
    intro f mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  have keys := NativeAnnLastRetained.keys .copied
  have keyed := NativeAnnLastRetained.checkpoints .copy
  have result := NativeAnnGeneralBetaExchange.keyed_trace actual_trace only (by decide +kernel)
    ready.1 ready.2.2 (keys.1.trans keys.2.symm) ⟨_,20,early_read⟩ ⟨40,keyed⟩
  have finish : (ann 14 15).after input s4 = s5 := by rfl
  simpa only [finish,List.length_cons,List.length_nil] using result.2.2.2.2

end S8S10.PortOrigin.NativeAnnGeneralBetaWitness
