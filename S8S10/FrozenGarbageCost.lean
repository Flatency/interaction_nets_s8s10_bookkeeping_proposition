import S8S10.FrozenGarbage
import S8S10.ErasureRank
import S8S10.ErasureDescent

namespace S8S10.FrozenGarbage

open Schedule
open ErasureRegion (OnlyErasing)
open ErasureRank (Ranked)

def startErase (t : Term) : RefState := ⟨net t,[]⟩

private theorem invariant (wf : r.net.WellFormed nativeSignature []) (only : OnlyErasing r.net)
    (rank : Ranked r.net) (pre : Trace (RefFire o) fs r u) :
    u.net.WellFormed nativeSignature [] ∧ Ranked u.net ∧
      ∀ f ∈ fs, f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
  induction pre with
  | nil => exact ⟨wf,rank,by simp⟩
  | @cons r f s fs u step _ ih =>
    have paid : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
      cases step with | fire active _ => exact only _ _ _ _ active
    obtain ⟨final,ranked,rest⟩ := ih (step.wellFormed wf) (ErasureRegion.preserve wf only step)
      (ErasureRank.preserve wf rank step paid)
    exact ⟨final,ranked,by simpa [paid] using rest⟩

/-- For any closed source, arbitrary oracle and arbitrary maximal schedule,
    erasing the suspended closed fragment leaves neither nodes nor wires.
    The exact number of native interactions is its initial wire count. -/
theorem cleanup (closed : t.Closed) (o : Oracle) :
    (∃ u, ReferenceDriver.finish? o (net t).wires.length (startErase t) = some u) ∧
      ∀ out, MaximalRun (RefStep o) (startErase t) out →
        ∃ u fs, out = some ((net t).wires.length,u) ∧ u.net = ⟨[],[]⟩ ∧
          Trace (RefFire o) fs (startErase t) u ∧
          ∀ f ∈ fs, f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
  have wf : (startErase t).net.WellFormed nativeSignature [] := wellFormed closed
  have only : OnlyErasing (startErase t).net := fun _ _ _ _ live => .inr (active_eraser closed live).2
  have rank : Ranked (startErase t).net := fun _ _ _ _ _ _ _ _ _ _ _ w => ranked t w
  obtain ⟨found,allRuns⟩ := ErasureRegion.terminates wf only o
  refine ⟨found,?_⟩
  intro out run
  obtain ⟨n,u,rfl,_,stop⟩ := allRuns out run
  cases run with
  | finite path _ =>
    obtain ⟨fs,tr,len⟩ := path.labels
    obtain ⟨endWF,endRank,erasers⟩ := invariant wf only rank tr
    obtain ⟨nodes,wires⟩ := ErasureRank.terminal_empty endWF endRank ((ref_terminal_iff o u).mp stop)
    have empty : u.net = ⟨[],[]⟩ := by cases h : u.net; simp_all
    have count := ErasureRegion.wire_balance wf only path
    rw [wires] at count
    exact ⟨u,fs,by simpa [startErase] using congrArg (fun k => some (k,u)) count,empty,tr,erasers⟩

end S8S10.FrozenGarbage
