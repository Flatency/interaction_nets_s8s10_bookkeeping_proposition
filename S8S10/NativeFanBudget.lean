import S8S10.NativeCoverageTree
import S8S10.NativeDriverBound
import S8S10.FixedReference

namespace S8S10.PortOrigin.NativeFanBudget

open FrontCopyFanHistory (compareRequests)
open FrontCopyFanRefinement (refinement)
open NativeCoverageTree (Covered)
open HistoryOracle (LiveFan)
open Schedule (Steps Terminal)

def fanCount (r : RefState) := r.past.countP fun f => f.action.pairing.isSome

/-- A terminal reference trace bounds each selected class of actions on
    every other native prefix from the same compiled closed term. -/
theorem action_bound (select : Action → Bool) (closed : t.Closed)
    (complete : Steps (RefStep compareRequests) n (refInit A t) z) (halt : Terminal (RefStep compareRequests) z)
    (pre : Steps (RefStep compareRequests) k (refInit A t) u) :
    u.past.countP (select ∘ Frame.action) ≤ z.past.countP (select ∘ Frame.action) := by
  obtain ⟨fs,full,_⟩ := complete.labels
  obtain ⟨ps,path,_⟩ := pre.labels
  have start := refinement.initial A t closed
  obtain ⟨cs,_,known,fullCommits,last⟩ := refinement.replayTrace full start
  obtain ⟨ds,_,partialRun,prefixCommits,_⟩ := refinement.replayTrace path start
  have stopped := refinement.coupled_halt (fun e => FrontCopyMachine.commit_visible e) last halt
  obtain ⟨rest,_,perm⟩ := Schedule.LabelDiamond.completePrefix
    (PhysicalSquare.labelDiamond FrontCopyMachine.implementation) known stopped partialRun
  have count := (perm.filterMap Charge.commit).countP_eq select
  simp only [List.filterMap_append,fullCommits,prefixCommits,List.countP_append,List.countP_map] at count
  simp only [FixedReference.past_of_trace path,FixedReference.past_of_trace full,refInit,List.append_nil,
    List.countP_reverse]
  omega

theorem prefix_bound (closed : t.Closed) (complete : Steps (RefStep compareRequests) n (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) (pre : Steps (RefStep compareRequests) k (refInit A t) u) :
    fanCount u ≤ fanCount z :=
  action_bound (fun a => a.pairing.isSome) closed complete halt pre

theorem live_lt (closed : t.Closed) (complete : Steps (RefStep compareRequests) n (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) (pre : Steps (RefStep compareRequests) k (refInit A t) u)
    (live : LiveFan u p m) : fanCount u < fanCount z := by
  let move : Trace.Move := ⟨p,m,.dupPos,.dupNeg⟩
  have enabled : move ∈ First.moves u.net := (First.mem_moves ..).mpr live
  have fired := pre.snoc ⟨_,NativeCoverageTree.next_fire enabled⟩
  have bound := prefix_bound closed complete halt fired
  simpa [NativeCoverageTree.next,fanCount,move,frameOf,actionOf] using bound

/-- A prefix that used all native fan commits excludes a further live fan,
    including one produced by any sequence of ordinary moves. -/
theorem exhausted (closed : t.Closed) (complete : Steps (RefStep compareRequests) n (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) (pre : Steps (RefStep compareRequests) k (refInit A t) u)
    (spent : fanCount u = fanCount z) (tail : Steps (RefStep compareRequests) l u v) :
    ¬ LiveFan v p m := by
  obtain ⟨_,path,_⟩ := pre.labels
  obtain ⟨_,later,_⟩ := tail.labels
  intro live
  have less := live_lt closed complete halt (path.append later).steps live
  have more : fanCount u ≤ fanCount v := by
    simp [fanCount,FixedReference.past_of_trace later]
  omega

theorem zero_covered (closed : t.Closed) (complete : Steps (RefStep compareRequests) n (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) (zero : fanCount z = 0) (q : SourcePrefixReplay.Lookup) :
    Covered q compareRequests (refInit A t) := by
  intro k u p m path live
  exact (Nat.not_lt_zero _ (zero ▸ live_lt closed complete halt path live)).elim

end S8S10.PortOrigin.NativeFanBudget
