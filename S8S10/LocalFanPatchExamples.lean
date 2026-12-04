import S8S10.LocalFanPatch
import S8S10.LastBranchDecision
import S8S10.LastCopyTerminalAlias
import S8S10.LastCopyCollision

namespace S8S10.PortOrigin.LocalFanPatch

open Schedule (Trace MaximalRun)

def lastCopy : Policy LastCopyDecision.Request :=
  ⟨LastCopyDecision.seed,LastCopyDecision.decision,LastCopyDecision.born⟩

def lastBranch : Policy LastBranchDecision.Request :=
  ⟨fun q => ⟨q.cut,false⟩,LastBranchDecision.decision,LastBranchDecision.born⟩

theorem lastCopy_records (r : RefState) : records lastCopy r = LastCopyDecision.atFan r := by
  have eq (xs) : history lastCopy (input r) xs = LastCopyDecision.history (input r) xs := by
    induction xs with
    | nil => rfl
    | cons f xs ih => rw [history,LastCopyDecision.history,ih]; rfl
  exact eq _

theorem lastBranch_records (r : RefState) : records lastBranch r = LastBranchDecision.atFan r := by
  have eq (xs) : history lastBranch (input r) xs = LastBranchDecision.history (input r) xs := by
    induction xs with
    | nil => rfl
    | cons f xs ih => rw [history,LastBranchDecision.history,ih]; rfl
  exact eq _

theorem lastCopy_oracle : oracle lastCopy = LastCopyDecision.oracle := by
  funext r p n
  unfold oracle
  rw [lastCopy_records]; rfl

theorem lastBranch_oracle : oracle lastBranch = LastBranchDecision.oracle := by
  funext r p n
  unfold oracle
  rw [lastBranch_records]; rfl

/-- Bare syntax is read from the actual physical quotient after erasing the
    fan records. -/
def bareRoot (g : Graph (Node R)) : Option Term := Readback.graphRoot? (Graph.mapLabels eraseNode g)

theorem bareRoot_decode (K : Policy R) (r : RefState) :
    bareRoot (graphOf (decode K r)) = Readback.graphRoot? (graphOf r.net) := by
  change Readback.graphRoot? (graphOf ((decode K r).mapLabels eraseNode)) = _
  rw [erase_decode]

open LastCopyCollision (source closed)
open LastCopyTerminalAlias (compressedEnd)
open ReferenceExamples (dupTerm)

/-- All schedules of the syntax-position machine halt after 29 local rules,
    including the erasures, with an unreadable bare application argument. -/
theorem lastCopy_maximal (run : MaximalRun (RunStep (implementation lastCopy))
    (start _ allLAPP source closed) out) :
    ∃ h, out = some (29,h) ∧ h.val = graphOf (decode lastCopy compressedEnd) ∧ bareRoot h.val = none ∧
      ∀ {cs}, Trace (LiveFire (implementation lastCopy)) cs (start _ allLAPP source closed) h →
        Cost.work 0 cs = 29 := by
  obtain ⟨fs,path,len⟩ := LastCopyTerminalAlias.runs.1.labels
  rw [←lastCopy_oracle] at path
  have stop := LastCopyTerminalAlias.halted.1
  rw [←lastCopy_oracle] at stop
  obtain ⟨h,result,rep,work⟩ := maximal lastCopy closed path stop run
  exact ⟨h,len ▸ result,rep,rep ▸ (bareRoot_decode ..).trans LastCopyTerminalAlias.compressed_plain,
    fun tr => by simpa only [noManagers,len] using work tr⟩

set_option maxRecDepth 100000 in
private theorem branch_root : Readback.graphRoot? (graphOf LastBranchDecision.endpoint.net) = some dupTerm :=
  by decide +kernel

/-- Recording the actual branch recovers D at the bare physical root after
    exactly 31 rules on every maximal schedule of this same input. -/
theorem lastBranch_maximal (run : MaximalRun (RunStep (implementation lastBranch))
    (start _ allLAPP source closed) out) :
    ∃ h, out = some (31,h) ∧ h.val = graphOf (decode lastBranch LastBranchDecision.endpoint) ∧
      bareRoot h.val = some dupTerm ∧ ∀ {cs}, Trace (LiveFire (implementation lastBranch)) cs
        (start _ allLAPP source closed) h → Cost.work 0 cs = 31 := by
  have path := LastBranchDecision.replay
  have stop := LastBranchDecision.terminal
  rw [←lastBranch_oracle] at path stop
  obtain ⟨h,result,rep,work⟩ := maximal lastBranch closed path stop run
  have len := LastBranchDecision.frames_length
  exact ⟨h,len ▸ result,rep,rep ▸ (bareRoot_decode ..).trans branch_root,
    fun tr => by simpa only [noManagers,len] using work tr⟩

end S8S10.PortOrigin.LocalFanPatch
