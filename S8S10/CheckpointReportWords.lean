import S8S10.CheckpointCopyWords
import S8S10.DescendantPortReport

namespace S8S10.PortOrigin.CheckpointReportWords

open Source (Addr binderAt)
open Development (Marked)
open FiniteSourceHistory (initial run addresses)
open RepeatedSource (markAt)
open CheckpointCopyWords (fromWord)
open DescendantPortReport (value projected sample)
open VariablePortReference (Ports)
open HistoryWireReference (table)

private theorem same_addresses (s u : Marked) (e : s.erase = u.erase) : addresses s = addresses u := by
  induction s generalizing u with
  | var => cases u <;> simp_all [Marked.erase,addresses]
  | lam _ _ ih => cases u <;> simp_all [Marked.erase,addresses]; rw [ih _ rfl]
  | app _ _ _ ih ij => cases u <;> simp_all [Marked.erase,addresses]; rw [ih _ rfl,ij _ rfl]

def sampleWords (s u : Marked) (v : Addr) : Option (Development.Mark × Development.Mark) := do
  let b ← binderAt u.erase v
  return (← (markAt u v).bind (fromWord s),← (markAt u b).bind (fromWord s))

def read (p : Ports) (s u : Marked) : Option FanJointWitness.Cells := do
  let f := value ((addresses u).filterMap (sampleWords s u))
  guard (p.all.all fun x => (f x).isSome)
  return table p f

/-- Given the chosen checkpoint and the actual reached marking, no copy
    trace or terminal/NF witness has to be passed to the observation. -/
theorem read_eq (start : run (initial t) pre = some s) (ran : run s xs = some u) :
    read p s u = DescendantPortReport.read p s xs := by
  obtain ⟨image,go,er⟩ := CheckpointPortDescendants.replay ran
  have samples : sampleWords s u = sample s image := by
    funext v
    simp only [sampleWords,CheckpointCopyWords.at_position start ran,sample,← er,
      CheckpointPortDescendants.ancestor,go,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases binderAt image.erase v with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      cases LampingResidualOrigins.parent s image v <;> cases LampingResidualOrigins.parent s image b <;> rfl
  simp [read,DescendantPortReport.read,go,samples,projected,same_addresses u image er.symm]

theorem exact (ct : t.Closed) (start : run (initial t) pre = some s) (ran : run s xs = some u) :
    read p s u = some rows ↔ VariablePortReference.observe? p s = some rows ∧
      DescendantPortReport.Represented p s xs := by
  rw [read_eq start ran,DescendantPortReport.read_iff ct start ran]

end S8S10.PortOrigin.CheckpointReportWords
