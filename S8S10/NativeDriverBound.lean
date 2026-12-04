import S8S10.ReferenceDriverAdequacy

namespace S8S10.PortOrigin.NativeDriverBound

open Schedule (Steps Terminal MaximalRun)
open FrontCopyFanHistory (compareRequests)
open FrontCopyFanRefinement (refinement)
open ReferenceDriver (finish?)

/-- A terminal native history bounds every schedule from the same closed
    input. The physical lifts preserve the individual step counts. -/
theorem prefix_le_halt (closed : t.Closed)
    (run : Steps (RefStep compareRequests) n (refInit A t) r) (halt : Terminal (RefStep compareRequests) r)
    (pre : Steps (RefStep compareRequests) k (refInit A t) u) : k ≤ n := by
  have start := refinement.initial A t closed
  obtain ⟨_,path,rel⟩ := refinement.replay_length (fun e => FrontCopyMachine.commit_visible e) start run
  obtain ⟨_,other,_⟩ := refinement.replay_length (fun e => FrontCopyMachine.commit_visible e) start pre
  have stop := refinement.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  obtain ⟨_,length,_⟩ := Schedule.completePrefix refinement.diamond path stop other
  omega

/-- Exact fuel criterion for the FrontCopy oracle over all native prefixes. -/
theorem finish_iff_bound (closed : t.Closed) (A : Placement) (fuel : Nat) :
    (finish? compareRequests fuel (refInit A t)).isSome = true ↔
      ∀ n u, Steps (RefStep compareRequests) n (refInit A t) u → n ≤ fuel := by
  constructor
  · intro yes n u pre
    obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨⟨_,le,run⟩,stop⟩ := ReferenceDriver.sound found
    exact Nat.le_trans (prefix_le_halt closed run stop pre) le
  · intro bound
    exact Option.isSome_iff_exists.mpr (ReferenceDriver.finish_of_bound bound)

/-- The attained terminal length is the length of every maximal native
    schedule, even when its native history differs from the driver's. -/
theorem maximal_length (closed : t.Closed) (found : finish? compareRequests fuel (refInit A t) = some r) :
    ∃ n ≤ fuel, Steps (RefStep compareRequests) n (refInit A t) r ∧
      ∀ {out}, MaximalRun (RefStep compareRequests) (refInit A t) out → ∃ u, out = some (n,u) := by
  obtain ⟨⟨n,le,path⟩,stop⟩ := ReferenceDriver.sound found
  refine ⟨n,le,path,?_⟩
  intro out schedule
  cases schedule with
  | finite other ended =>
    have eq := Nat.le_antisymm (prefix_le_halt closed path stop other) (prefix_le_halt closed other ended path)
    exact ⟨_,by rw [eq]⟩
  | infinite infinite =>
    obtain ⟨_,pre⟩ := infinite.prefixOfLength (n+1)
    have := prefix_le_halt closed path stop pre
    omega

end S8S10.PortOrigin.NativeDriverBound
