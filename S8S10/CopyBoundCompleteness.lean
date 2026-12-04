import S8S10.CopyStepBound
import S8S10.ReferenceDriverAdequacy

namespace S8S10.PortOrigin.FrontCopyFanRefinement

open Schedule
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open FrontCopyTerminal (fanObservation)
open AffinePotential (copies)

/-- A bound shared by all finite prefixes of this input. It counts syntax
    copying and COMM, including events in disconnected components. -/
def BoundedCopies (A : Placement) (t : Term) : Prop :=
  ∃ b : Nat, ∀ {fs r}, Trace (RefFire compareRequests) fs (refInit A t) r →
    copies (fs.map Frame.action) ≤ b

theorem halt_iff_bounded_copies (closed : t.Closed) (A : Placement) :
    (∃ k r, ReferenceDriver.finish? compareRequests k (refInit A t) = some r) ↔ BoundedCopies A t := by
  constructor
  · rintro ⟨k,r,done_⟩
    obtain ⟨⟨n,_,native⟩,stop⟩ := ReferenceDriver.sound done_
    have initial := refinement.initial A t closed
    obtain ⟨_,actual,rel⟩ := refinement.replay_length (fun e => FrontCopyMachine.commit_visible e) initial native
    have terminal := refinement.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel stop
    refine ⟨n,?_⟩
    intro fs u prefixRun
    obtain ⟨_,pre,_⟩ := refinement.replay_length (fun e => FrontCopyMachine.commit_visible e) initial prefixRun.steps
    obtain ⟨_,bound,_⟩ := completePrefix refinement.diamond actual terminal pre
    have count : copies (fs.map Frame.action) ≤ fs.length := by
      simpa [copies] using List.countP_le_length (p := AffinePotential.copiesSyntaxOrComm) (l := fs.map Frame.action)
    omega
  · rintro ⟨b,count⟩
    refine ⟨6 * (compileRoot A t).nodes.length + 11*b,ReferenceDriver.finish_of_bound ?_⟩
    intro n r pre
    obtain ⟨fs,path,len⟩ := pre.labels
    have overall := AffinePotential.compiled_prefix closed path
    have paying := count path
    omega

/-- For normalizable closed inputs the remaining liveness obligation can
    concern just copy events. The turn-by-turn scheduler is unrestricted. -/
theorem meets_iff_copy_bound (meaning : Paired) :
    MeetsSpec meaning compareRequests implementation interpretation RetainedRoot.physical
      (fun _ u => u) fanObservation ↔ Answers meaning compareRequests ∧
      (∀ {A t k r}, t.Closed → ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
        ∃ v, fanObservation.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) → BoundedCopies allLAPP t) := by
  rw [meets_iff_driver]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun complete _ closed nf => (halt_iff_bounded_copies closed _).mp (complete closed nf),
     fun bounded _ closed nf => (halt_iff_bounded_copies closed _).mpr (bounded closed nf)⟩

end S8S10.PortOrigin.FrontCopyFanRefinement
