import S8S10.NativeAnnBetaExchange
import S8S10.NativeAnnLastRetained
import S8S10.NativeAnnLastSource

/-! The existing compiled ANN-last trajectory, now using the structural
exchange theorem instead of a hand-assembled source reduction. -/
namespace S8S10.PortOrigin.NativeAnnBetaExchangeWitness
open NativeAnnBetaExchange NativeAnnLastWitness
open Lineage.Orders

abbrev input := NativeAnnLastSource.input
abbrev early := (ann 14 15).after input s2

/-- The same source request pair and source rows already select ANN before
either beta. This uses the real history, not a constant replacement oracle. -/
theorem ready : ActiveAt nativeSignature s2.net 14 15 .dupPos .dupNeg ∧
    Lineage.requestsAt input s2 14 15 = some (NativeAnnLastSource.request,NativeAnnLastSource.request) ∧
    Lineage.answer input s2 14 15 = some true := by
  decide +kernel

theorem corridor : Corridor input 14 15 s2 s4 2 := by
  have first : (beta 12 8).after input s2 = s3 := by rfl
  have second : (beta 13 9).after input s3 = s4 := by rfl
  refine branch_step (i := 12) (j := 8) (b := false) (by decide +kernel)
    (by decide +kernel) ready.1 ready.2.2 (by decide +kernel) (by decide +kernel) ?_
  rw [first]
  refine branch_step (i := 13) (j := 9) (b := true) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [second]
  exact .nil

/-- Only the early endpoint is read as input to the structural theorem. -/
theorem early_read : DemandTransparentRead.readAt early.net 20 [] (.pin 0) = some afterFirstSource := by
  decide +kernel

/-- The output term and count are inferred. No target reading is a premise. -/
theorem inferred : ∃ w count, Schedule.Steps Term.Beta count afterFirstSource w ∧
    DemandTransparentRead.ReadsRoot s5.net w := by
  have keys := NativeAnnLastRetained.keys .copied
  have keyed := NativeAnnLastRetained.checkpoints .copy
  have run := keyed_corridor corridor (by decide +kernel) ready.1 ready.2.2
    (keys.1.trans keys.2.symm) ⟨_,20,early_read⟩ ⟨40,keyed⟩
  have finish : (ann 14 15).after input s4 = s5 := by rfl
  simpa only [finish] using run.2.2

/-- Compare the independently known endpoint only after deriving it. The
new proof of source reduction uses the exchange theorem and read uniqueness. -/
theorem source_reduces : afterFirstSource.Reduces target := by
  obtain ⟨w,count,steps,seen⟩ := inferred
  have eq := DemandTransparentRead.ReadsAt.unique seen ⟨9,final_root_read⟩
  exact eq ▸ NativeResidualBeta.reduces steps

/-- The alternative schedule is also admitted by the same source-row policy.
This is a proof-side permutation, not a modification of the requested run. -/
theorem early_replay : Lineage.replay input [(5,4),(11,10),(14,15),(12,8),(13,9)] =
    some ⟨(beta 13 9).after input ((beta 12 8).after input early)⟩ := by rfl

end S8S10.PortOrigin.NativeAnnBetaExchangeWitness
