import S8S10.ReferenceDriver
import S8S10.FrontCopyFanRefinement

namespace S8S10.Refinement

open Schedule
variable {B : Implementation R M} {read : Observer R M} {o : Oracle} {obs : ReferenceObservation}

theorem replay_length (sim : Refinement o B read obs)
    (visible : ∀ {g h : Live B} {c}, LiveFire B g c h → c.commit.isSome)
    (rel : sim.related r h) (run : Steps (RefStep o) n r s) :
    ∃ g, Steps (RunStep B) n h g ∧ sim.related s g := by
  obtain ⟨fs,path,len⟩ := run.labels
  obtain ⟨cs,g,lift,paid,relation⟩ := sim.replayTrace path rel
  have same := congrArg List.length paid
  rw [visible_length visible lift,List.length_map,len] at same
  exact ⟨g,same ▸ lift.steps,relation⟩

theorem coupled_halt (sim : Refinement o B read obs)
    (visible : ∀ {g h : Live B} {c}, LiveFire B g c h → c.commit.isSome)
    (rel : sim.related r h) (stop : Terminal (RefStep o) r) : Terminal (RunStep B) h := by
  rintro g ⟨c,edge⟩
  rcases sim.forward rel edge with silent | ⟨f,s,_,_,native,_⟩
  · have := visible edge
    simp [silent.1] at this
  · exact stop s ⟨f,native⟩

/-- Completeness of the concrete driver in native steps. A known halt
    forces the driver to stop at the same length. Its raw history can
    differ from the witness history; their observers agree on every term. -/
theorem drive_of_halt (sim : Refinement o B read obs)
    (visible : ∀ {g h : Live B} {c}, LiveFire B g c h → c.commit.isSome)
    (related : sim.related r g) (run : Steps (RefStep o) n r s) (halt : Terminal (RefStep o) s) :
    ∃ u, ReferenceDriver.finish? o n r = some u ∧ Steps (RefStep o) n r u ∧
      ∀ v, obs.denotes s v ↔ obs.denotes u v := by
  obtain ⟨h,lift,rel⟩ := sim.replay_length visible related run
  have stop := sim.coupled_halt visible rel halt
  have bounded k t (prefixRun : Steps (RefStep o) k r t) : k ≤ n := by
    obtain ⟨_,lifted,_⟩ := sim.replay_length visible related prefixRun
    obtain ⟨_,length,_⟩ := completePrefix sim.diamond lift stop lifted
    omega
  obtain ⟨u,done_⟩ := ReferenceDriver.finish_of_bound bounded
  obtain ⟨⟨k,_,path⟩,terminal⟩ := ReferenceDriver.sound done_
  obtain ⟨z,copied,coupled⟩ := sim.replay_length visible related path
  have stop' := sim.coupled_halt visible coupled terminal
  obtain ⟨eq,length⟩ := (randomDescent sim.diamond lift stop).1 copied stop'
  subst z
  exact ⟨u,done_,length ▸ path,fun v => (sim.observe rel stop v).symm.trans (sim.observe coupled stop v)⟩

end S8S10.Refinement

namespace S8S10.PortOrigin.FrontCopyFanRefinement

open FrontCopyMachine (implementation)
open FrontCopyFanHistory (compareRequests)
open FrontCopyTerminal (fanObservation)
open ReferenceDriver (finish?)

/-- Source correctness and all-LAPP completeness can be proved for one
    executable schedule. The independent fan-answer obligation continues
    to range over every reachable meeting of every schedule. -/
theorem meets_iff_driver (meaning : Paired) :
    MeetsSpec meaning compareRequests implementation interpretation RetainedRoot.physical
      (fun _ u => u) fanObservation ↔ Answers meaning compareRequests ∧
      (∀ {A t k r}, t.Closed → finish? compareRequests k (refInit A t) = some r →
        ∃ v, fanObservation.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, finish? compareRequests k (refInit allLAPP t) = some r) := by
  rw [meets_iff_conversion]
  constructor
  · rintro ⟨answers,terminal,complete⟩
    refine ⟨answers,?_,?_⟩
    · intro A t k r closed found
      obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound found
      exact terminal closed path stop
    · intro t closed nf
      obtain ⟨k,r,path,stop⟩ := complete closed nf
      obtain ⟨u,done_,_⟩ := refinement.drive_of_halt (fun e => FrontCopyMachine.commit_visible e)
        (refinement.initial allLAPP t closed) path stop
      exact ⟨k,u,done_⟩
  · rintro ⟨answers,sound,complete⟩
    refine ⟨answers,?_,?_⟩
    · intro A t k r closed path stop
      obtain ⟨u,done_,_,reads⟩ := refinement.drive_of_halt (fun e => FrontCopyMachine.commit_visible e)
        (refinement.initial A t closed) path stop
      obtain ⟨v,root,beta⟩ := sound closed done_
      exact ⟨v,(reads v).mpr root,beta⟩
    · intro t closed nf
      obtain ⟨_,_,done_⟩ := complete closed nf
      obtain ⟨⟨k,_,path⟩,stop⟩ := ReferenceDriver.sound done_
      exact ⟨k,_,path,stop⟩

end S8S10.PortOrigin.FrontCopyFanRefinement
