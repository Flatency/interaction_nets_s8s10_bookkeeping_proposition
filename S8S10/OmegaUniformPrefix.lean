import S8S10.NativeUniformBudget
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.OmegaUniformPrefix

open FrontCopyFanHistory (compareRequests)
open NativeUniformBudget (checkPrefix)
open PublicPrefixReplay (base)
open OmegaPrefixReplay (observers)

def initial := refInit (fun _ => true) ReferenceExamples.omega
def lookup := SourcePrefixReplay.bounded (base observers)

/-- After the first COMM, schedule the waiting lambda copy before the
    application spread. Its new fan is already live at depth five. -/
def secondComm := NativeCoverageTree.next compareRequests OmegaSocketBindings.crossed ⟨9,12,.lam,.dupNeg⟩

theorem second_reached : Schedule.Steps (RefStep compareRequests) 5 initial secondComm := by
  have comm : ReferenceDriver.next compareRequests SpreadCopyOmega.encounter = some OmegaSocketBindings.crossed :=
    (Option.some_get _).symm
  have copy : (⟨9,12,.lam,.dupNeg⟩ : Trace.Move) ∈ First.moves OmegaSocketBindings.crossed.net := by decide +kernel
  exact (((SpreadCopyOmega.reached compareRequests).snoc (ReferenceDriver.next_step comm)).snoc
    ⟨_,NativeCoverageTree.next_fire copy⟩)

theorem second_site : HistoryOracle.LiveFan secondComm 18 13 ∧
    compareRequests secondComm 18 13 = false ∧ lookup 0 secondComm 18 13 = none ∧
    lookup 1 secondComm 18 13 = some false := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

/-- If the application spread fires first, two ANN pairs are live together
    at the same depth as the second COMM on the preceding schedule. -/
theorem ann_at_five :
    let r := OmegaSocketBindings.frontier false
    Schedule.Steps (RefStep compareRequests) 5 initial r ∧
      HistoryOracle.LiveFan r 19 11 ∧ HistoryOracle.LiveFan r 15 18 ∧
      compareRequests r 19 11 = true ∧ compareRequests r 15 18 = true := by
  refine ⟨OmegaSocketBindings.reached false,?_⟩
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem zero_through_five : checkPrefix (lookup 0) compareRequests 5 initial = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem one_through_eight : checkPrefix (lookup 1) compareRequests 8 initial = true := by decide +kernel

/-- The all-schedule source budget first increases at horizon six. At that
    horizon the checker includes every live pair after five native fires. -/
theorem exact_budget (limit : h ≤ 8) :
    checkPrefix (lookup fuel) compareRequests h initial = true ↔ h ≤ 5 ∨ 1 ≤ fuel := by
  constructor
  · intro passed
    by_cases small : h ≤ 5
    · exact .inl small
    · right
      cases fuel with
      | zero =>
        have seen := NativeUniformBudget.checkPrefix_iff.mp passed
          (show 5 < h by omega) second_reached second_site.1
        rw [second_site.2.2.1] at seen
        contradiction
      | succ k => omega
  · intro enough
    apply NativeUniformBudget.checkPrefix_iff.mpr
    intro k u p n len path live
    rcases enough with early | budget
    · exact SourcePrefixReplay.enlarge_hit
        (NativeUniformBudget.checkPrefix_iff.mp zero_through_five (Nat.lt_of_lt_of_le len early) path live)
        (Nat.zero_le _)
    · exact SourcePrefixReplay.enlarge_hit
        (NativeUniformBudget.checkPrefix_iff.mp one_through_eight (Nat.lt_of_lt_of_le len limit) path live)
        budget

end S8S10.PortOrigin.OmegaUniformPrefix
