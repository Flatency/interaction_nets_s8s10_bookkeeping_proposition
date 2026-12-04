import S8S10.AffineBeta
import S8S10.CopyStepBound
import S8S10.ReferenceDriverAdequacy
import S8S10.FanFreeDescent
import S8S10.FanFreeReadback

namespace S8S10.AffineSchedules

open Schedule
open PortOrigin.FrontCopyTerminal (fanObservation)

def finish (A : Placement) (t : Term) :=
  ReferenceDriver.finish? (FixedReference.oracle false) (6 * (compileRoot A t).nodes.length) (refInit A t)

theorem halts (closed : t.Closed) (aff : t.Affine) (A : Placement) :
    ∃ r, finish A t = some r :=
  ReferenceDriver.finish_of_bound (fun _ _ h => AffinePotential.affine_steps closed aff h)

theorem every_schedule (closed : t.Closed) (aff : t.Affine) (done_ : finish A t = some r) :
    ∃ n ≤ 6 * (compileRoot A t).nodes.length,
      (∀ o, Steps (RefStep o) n (refInit A t) r ∧ Terminal (RefStep o) r) ∧
      ∀ o out, MaximalRun (RefStep o) (refInit A t) out →
        ∃ u, out = some (n,u) ∧ graphOf u.net = graphOf r.net ∧
          ∀ v, fanObservation.denotes u v ↔ Readback.graphRoot? (graphOf r.net) = some v := by
  obtain ⟨⟨n,bound,path⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,len⟩ := path.labels
  have free := aff.fanFree A
  have off := (FanFree.trace free tr).2
  refine ⟨n,bound,fun o => ⟨len ▸ ((FanFree.trace_iff free _ o).mp tr).steps,
    (ref_terminal_iff o r).mpr ((ref_terminal_iff _ r).mp stop)⟩,?_⟩
  intro o out run
  obtain ⟨u,gs,eq,route,same,_⟩ := FanFreeDescent.maximal (compileRoot_wellFormed A t closed) tr stop off run
  have final := (FanFree.trace free route).1
  refine ⟨u,len ▸ eq,same,fun v => ?_⟩
  rw [PortOrigin.FanFreeReadback.retained_iff u (fun i hm => (final _ _ hm).1 rfl)]
  change GraphReadsRoot (graphOf u.net) v ↔ _
  rw [same,Readback.graphRoot_spec]

/-- Both computations have derived bounds. An absent source result or
    an absent root result cannot pass the check. -/
def check (A : Placement) (t : Term) : Bool :=
  match finish A t, t.normalizeFor ((t.treeSize-1)/3) with
  | some r, some nf => Readback.graphRoot? (graphOf r.net) == some nf
  | _, _ => false

/-- A decision procedure for a given affine input and placement. The right
    hand side quantifies arbitrary history-sensitive oracles and scheduling,
    and asks for a real source normal form at each physical reference halt. -/
theorem check_iff (closed : t.Closed) (aff : t.Affine) (A : Placement) :
    check A t = true ↔
      ∀ o out, MaximalRun (RefStep o) (refInit A t) out →
        ∃ n u v, out = some (n,u) ∧ fanObservation.denotes u v ∧ t.NormalFormOf v := by
  obtain ⟨r,done_⟩ := halts closed aff A
  obtain ⟨nf,source⟩ := aff.normalizeFor
  have normal := Term.normalizeFor_sound source
  obtain ⟨n,_,atEnd,allRuns⟩ := every_schedule closed aff done_
  simp only [check,done_,source,beq_iff_eq]
  constructor
  · intro agrees o out run
    obtain ⟨u,eq,_,root⟩ := allRuns o out run
    exact ⟨n,u,nf,eq,(root _).mpr agrees,normal⟩
  · intro correct
    let o := FixedReference.oracle false
    have maximal := MaximalRun.finite (atEnd o).1 (atEnd o).2
    obtain ⟨_,_,v,eq,reads,sourceNF⟩ := correct o _ maximal
    cases eq
    obtain ⟨_,eq,_,root⟩ := allRuns o _ maximal
    cases eq
    exact normal.unique sourceNF ▸ (root _).mp reads

/-- Refinement transfers the uniform native halt to the unrestricted
    physical scheduler even when the independent source check is false. -/
theorem physical (closed : t.Closed) (aff : t.Affine) (A : Placement) :
    ∃ n ≤ 6 * (compileRoot A t).nodes.length,
      ∃ h, Steps (RunStep PortOrigin.FrontCopyMachine.implementation) n
        (start PortOrigin.FrontCopyMachine.implementation A t closed) h ∧
      Terminal (RunStep PortOrigin.FrontCopyMachine.implementation) h ∧
      (∀ out, MaximalRun (RunStep PortOrigin.FrontCopyMachine.implementation)
        (start PortOrigin.FrontCopyMachine.implementation A t closed) out → out = some (n,h)) ∧
      (check A t = true ↔ ∃ v, PortOrigin.RetainedRoot.physical h.val v ∧ t.NormalFormOf v) := by
  obtain ⟨r,done_⟩ := halts closed aff A
  obtain ⟨n,bound,finished,allRuns⟩ := every_schedule closed aff done_
  let sim := PortOrigin.FrontCopyFanRefinement.refinement
  let o := PortOrigin.FrontCopyFanHistory.compareRequests
  obtain ⟨p,stop⟩ := finished o
  obtain ⟨h,actual,coupled⟩ := sim.replay_length (fun e => PortOrigin.FrontCopyMachine.commit_visible e)
    (sim.initial A t closed) p
  have halt := sim.coupled_halt (fun e => PortOrigin.FrontCopyMachine.commit_visible e) coupled stop
  refine ⟨n,bound,h,actual,halt,fun _ => maximalOutcome sim.diamond actual halt,?_⟩
  obtain ⟨nf,source⟩ := aff.normalizeFor
  have root : ∀ v, fanObservation.denotes r v ↔ Readback.graphRoot? (graphOf r.net) = some v := by
    obtain ⟨_,eq,_,reads⟩ := allRuns o _ (.finite p stop)
    cases eq
    exact reads
  simp only [check,done_,source,beq_iff_eq]
  refine ⟨fun matched => ⟨nf,(sim.observe coupled halt _).mpr ((root _).mpr matched),
    Term.normalizeFor_sound source⟩,?_⟩
  rintro ⟨v,read,nf_v⟩
  exact (Term.normalizeFor_sound source).unique nf_v ▸ (root v).mp ((sim.observe coupled halt v).mp read)

end S8S10.AffineSchedules
