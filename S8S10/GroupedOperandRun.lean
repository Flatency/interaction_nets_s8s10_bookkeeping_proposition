import S8S10.GroupedSourceCoverage
import S8S10.GroupedOperandExample

namespace S8S10.PortOrigin.GroupedOperandRun

open GroupedOperandExample (source state pos neg closed reached active ports port)
open Schedule (Trace Steps)
open FrontCopyFanHistory (compareRequests)
open ForkOperandReplay (reference base locate)

/-- Only the object coordinate of each auxiliary and one use of the
    outer binder enter the source-site proof. The other uses of the
    compiler fork are recovered by the coverage theorem. -/
theorem located (operand : Bool) : locate state (pos operand) (neg operand) = some [] := by
  apply (GroupedOperandCoverage.locate_iff closed reached).mpr
  refine ⟨GroupedOperandExample.anchor operand,_,_,[GroupedOperandExample.child operand],rfl,?_,?_,?_⟩
  · cases operand <;> rfl
  · intro b
    simp only [(ports operand b).1,(ports operand b).2,Option.map_some]
    exact ⟨rfl,rfl⟩
  · refine ⟨_,[.fn,.body,.fn,.fn],(ports operand false).1,?_,?_⟩
    · decide +revert
    · decide

/-- A real physical delay fixes one native trace and endpoint for both
    sites. A site that was left waiting still admits its ANN crossing and
    all subsequent finite fan-free reads under every public completion. -/
theorem physical_delay (delay : Trace (Fire FrontCopyMachine.machine) cs
    (graphOf (FrontCopyReplay.decode state)) target) :
    ∃ fs r, Trace (RefFire compareRequests) fs state r ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      graphOf (FrontCopyReplay.decode r) = target ∧
      ∀ operand, (∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (pos operand,neg operand)) →
      ∀ v rem, NestedSpreadReplay.Crosses r (pos operand) (neg operand) true (fun _ => reference v rem) := by
  obtain ⟨fs,r,path,paid,here,_,_⟩ := FrontCopyPrefixRead.lift closed reached delay
  refine ⟨fs,r,path,paid,here,?_⟩
  intro operand skip v rem
  obtain ⟨live,kept⟩ := ForkOperandReplay.retained path skip (reference_compiled_wellFormed closed reached)
    (active operand)
  obtain ⟨_,start,_⟩ := reached.labels
  exact ForkOperandReplay.cross v rem closed (start.append path).steps live (kept.trans (located operand))

def afterOperands := Nat.repeat (ReferenceDriver.tick compareRequests) 13 (refInit allLAPP source)

private def fixed : PublicPrefixReplay.Observers :=
  ⟨HistoryOracle.witness,fun _ => ⟨[],[]⟩,fun _ => ⟨[],[],[]⟩⟩

theorem thirteen :
    afterOperands.past.length = 13 ∧
    afterOperands.past.reverse.filterMap (fun f => f.action.pairing) = [false,true,true] ∧
    ∀ v rem, Trace (RefFire (reference v rem)) afterOperands.past.reverse (refInit allLAPP source) afterOperands := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 13 (refInit allLAPP source)
  obtain ⟨fs,run,_⟩ := pre.labels
  have hist : afterOperands.past = fs.reverse ++ [] := FixedReference.past_of_trace run
  have path : Trace (RefFire compareRequests) afterOperands.past.reverse (refInit allLAPP source) afterOperands := by
    simpa [hist] using run
  have ok : SourcePrefixReplay.accepts (SourcePrefixReplay.bounded (base fixed) 0) [] afterOperands.past.reverse := by
    decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro v rem
  have start := (ForkOperandReplay.replay_iff fixed closed .nil path).mpr
    ⟨0,fun _ le => SourcePrefixReplay.enlarge ok le⟩ rem
  exact (PublicPrefixReplay.observer_trace fixed v (ForkChildReference.extend (ForkOperandReplay.extend rem))
    closed .nil path).mp start

/-- The next positive principal comes from copying an already-copied
    lambda. The negative principal is a replica in slot 1 of the first
    COMM. Both producer trees are still recoverable from the history. -/
theorem next_births :
    let lam := SocketCausality.Tree.input (.lambda [.arg])
    let outer := SocketCausality.Tree.input (.fork [.fn] [.fn,.body,.fn,.arg])
    let child := SocketCausality.Tree.input (.fork [.fn] [.fn,.body,.arg])
    let inner := SocketCausality.Tree.input (.fork [.arg] [.arg,.body,.arg])
    SocketCausality.atNode afterOperands 22 .dupPos =
      some (DynamicBinderAncestry.lamOut 2 (DynamicBinderAncestry.lamOut 1 lam outer) child) ∧
    SocketCausality.atNode afterOperands 35 .dupNeg =
      some (DynamicBinderAncestry.commOut 1 (DynamicBinderAncestry.lamOut 2 lam outer) inner) := by decide +kernel

/-- At the next scheduled principals the producer search no longer
    reaches an original lambda spread. All four individual socket reads
    also fail, independently of which public completion is supplied. -/
theorem next_ports :
    (First.moves afterOperands.net).head? = some ⟨22,35,.dupPos,.dupNeg⟩ ∧
    OperandRequestHistory.anchor afterOperands 22 35 = none ∧
    ∀ b, PropagatedSocket.socket afterOperands 22 .dupPos b = none ∧
         PropagatedSocket.socket afterOperands 35 .dupNeg b = none := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro b
  cases b <;> decide +kernel

theorem next_miss (v : PublicPrefixReplay.Observers) :
    SourcePrefixReplay.semantic (base v) afterOperands 22 35 = none ∧
    ∀ budget, SourcePrefixReplay.bounded (base v) budget afterOperands 22 35 = none := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 13 (refInit allLAPP source)
  have early : PublicPrefixReplay.base v afterOperands 22 35 = none :=
    (PublicPrefixReplay.base_eq v fixed closed pre).trans (by decide +kernel)
  have child : ForkChildSearch.query afterOperands 22 35 = none := by decide +kernel
  have noBase : base v afterOperands 22 35 = none := by
    simp [base,ForkOperandReplay.query,locate,next_ports.2.1,ForkChildSearch.base,early,child]
  have comm : DynamicBinderMeeting.locate afterOperands 22 35 = none := by decide +kernel
  have ann : FrozenFanContact.locate afterOperands 22 35 = none := by decide +kernel
  have absent ms b : ¬ FanBindingSearch.Witness afterOperands 22 35 ms b := by
    cases b <;> simp [FanBindingSearch.Witness,DynamicBinderMeeting.query,FrozenFanContact.query,comm,ann]
  constructor
  · cases h : FanBindingSearch.support afterOperands 22 35 with
    | none => simp [SourcePrefixReplay.semantic,noBase,h]
    | some b => obtain ⟨ms,hit⟩ := FanBindingSearch.support_iff.mp h; exact (absent ms b hit).elim
  · intro budget
    cases h : FanBindingSearch.answer afterOperands 22 35 budget with
    | none => simp [SourcePrefixReplay.bounded,noBase,h]
    | some b => obtain ⟨ms,_,hit⟩ := FanBindingSearch.answer_iff.mp h; exact (absent ms b hit).elim

/-- The two completions can actually fire different patches at the same
    live contact. Its binding semantics remains to be determined. -/
theorem next_fallback (v : PublicPrefixReplay.Observers) (b : Bool) :
    ∃ f u, RefFire (reference v (fun _ _ _ => b = true)) afterOperands f u ∧
      (f.positiveId,f.negativeId) = (22,35) ∧ f.action.pairing = some b ∧
      Trace (RefFire (reference v (fun _ _ _ => b = true))) (afterOperands.past.reverse ++ [f])
        (refInit allLAPP source) u := by
  classical
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 13 (refInit allLAPP source)
  have live : HistoryOracle.LiveFan afterOperands 22 35 :=
    (First.mem_moves afterOperands.net _).mp (List.mem_of_mem_head? next_ports.1)
  have bit : reference v (fun _ _ _ => b = true) afterOperands 22 35 = b := by
    rw [ForkOperandReplay.at_fan (r := afterOperands) v (fun _ _ _ => b = true) closed pre live,(next_miss v).1]
    simp
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl b)
  have edge := RefFire.fire (oracle := reference v (fun _ _ _ => b = true)) live (bit.symm ▸ rule)
  exact ⟨_,_,edge,rfl,congrArg some bit,(thirteen.2.2 v _).append (.cons edge .nil)⟩

/-- For this fixed family of source windows the missing pairing premise
    is actually false, already on one closed all-LAPP input. -/
theorem not_covered (v : PublicPrefixReplay.Observers) :
    ¬ GroupedSourceCoverage.Covers v allLAPP source := by
  intro cover
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 13 (refInit allLAPP source)
  have live := (First.mem_moves afterOperands.net _).mp (List.mem_of_mem_head? next_ports.1)
  have h := (GroupedSourceCoverage.total_iff v closed allLAPP).mp cover pre live
  change (SourcePrefixReplay.semantic (base v) afterOperands 22 35).isSome = true at h
  rw [(next_miss v).1] at h
  contradiction

end S8S10.PortOrigin.GroupedOperandRun
