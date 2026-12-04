import S8S10.ResidualRequestReadback

namespace S8S10.PortOrigin.BadGroupedTerminal

open GroupedRequestMachine (Node Record eraseTag init implementation machine)
open ResidualRequestAlignment (compareRequests)
open ResidualRequestReadback (observation refinement)
open Schedule (Trace Terminal MaximalRun)

/-- At this graph the retained observer delivers no source normal form. -/
def NoCorrectRead (t : Term) (g : Graph Node) : Prop :=
  ¬ ∃ v, RetainedRoot.physical g v ∧ t.NormalFormOf v

theorem NoCorrectRead.wrong (seen : RetainedRoot.physical g v) (wrong : ¬ t.NormalFormOf v) :
    NoCorrectRead t g := by
  rintro ⟨w,also,nf⟩
  exact wrong (RetainedRoot.physical_unique also seen ▸ nf)

theorem NoCorrectRead.different (seen : RetainedRoot.physical g v)
    (nf : t.NormalFormOf w) (different : v ≠ w) : NoCorrectRead t g :=
  wrong seen fun read => different (read.unique nf)

/-- The ordinary decoder is tried first. When it is blocked, failure at
    every fuel rules out an observation from the retained decoder as well. -/
theorem NoCorrectRead.unreadable
    (blocked : Readback.graphRoot? (Graph.mapLabels eraseTag g) = none)
    (empty : ∀ k, GroupedKeyedObservation.atFuel g k = none) : NoCorrectRead t g := by
  rintro ⟨v,seen,_⟩
  obtain ⟨k,read⟩ : GroupedKeyedObservation.Reads g v := by
    simpa only [RetainedRoot.physical,RetainedRoot.atRoot,blocked] using seen
  simp [empty k] at read

private theorem lift_terminal (closed : t.Closed)
    (run : Trace (Fire machine) cs (graphOf (init A t)) g) (halt : Terminal (PhysStep machine) g) :
    ∃ h : Live implementation, h.val = g ∧ Trace (LiveFire implementation) cs (start implementation A t closed) h ∧
      Terminal (RunStep implementation) h := by
  obtain ⟨h,out,path⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) run
    (start implementation A t closed) rfl
  exact ⟨h,out,path,fun next ⟨c,step⟩ => halt next.val ⟨c,out ▸ (step : Fire machine h.val c next.val)⟩⟩

/-- A single failing physical terminal on any marking contradicts the public
    specification for every reference oracle and resource bound. -/
theorem not_meets (closed : t.Closed) (run : Trace (Fire machine) cs (graphOf (init A t)) g)
    (halt : Terminal (PhysStep machine) g) (bad : NoCorrectRead t g) :
    ¬ MeetsSpec meaning o implementation I RetainedRoot.physical F obs := by
  rintro ⟨base,_,sim,_,_⟩
  obtain ⟨h,rfl,path,stop⟩ := lift_terminal closed run halt
  obtain ⟨⟨v,seen⟩,sound⟩ := completed_sound base sim closed path stop
  exact bad ⟨v,seen,sound v seen⟩

/-- For the reconstructed structural oracle the physical counterexample
    gives an actual reachable terminal violating reference soundness. -/
theorem native_failure (closed : t.Closed) (run : Trace (Fire machine) cs (graphOf (init A t)) g)
    (halt : Terminal (PhysStep machine) g) (bad : NoCorrectRead t g) :
    ∃ k r, Schedule.Steps (RefStep compareRequests) k (refInit A t) r ∧ Terminal (RefStep compareRequests) r ∧
      ¬ ∃ v, observation.denotes r v ∧ t.NormalFormOf v := by
  obtain ⟨h,rfl,path,stop⟩ := lift_terminal closed run halt
  obtain ⟨frames,r,native,_,related⟩ := refinement.project (refinement.initial A t closed) path
  exact ⟨frames.length,r,native.steps,refinement.terminal_reflects related stop,fun ⟨v,read,nf⟩ =>
    bad ⟨v,(refinement.observe related stop v).2 read,nf⟩⟩

/-- The failure persists at the endpoint of every maximal native schedule. -/
theorem every_native_maximal (closed : t.Closed) (run : Trace (Fire machine) cs (graphOf (init A t)) g)
    (halt : Terminal (PhysStep machine) g) (bad : NoCorrectRead t g)
    (maximal : MaximalRun (RefStep compareRequests) (refInit A t) outcome) :
    ∃ r, outcome = some (cs.length,r) ∧ ¬ ∃ v, observation.denotes r v ∧ t.NormalFormOf v := by
  obtain ⟨h,rfl,path,stop⟩ := lift_terminal closed run halt
  obtain ⟨r,finish,agree⟩ := ResidualRequestReadback.maximal_of_physical closed path stop maximal
  exact ⟨r,finish,fun ⟨v,read,nf⟩ => bad ⟨v,(agree v).1 read,nf⟩⟩

theorem not_adequate (closed : t.Closed) (run : Trace (Fire machine) cs (graphOf (init A t)) g)
    (halt : Terminal (PhysStep machine) g) (bad : NoCorrectRead t g) :
    ¬ ReferenceAdequate meaning compareRequests observation := by
  obtain ⟨_,_,path,stop,failed⟩ := native_failure closed run halt bad
  exact fun base => failed (base.sound closed path stop)

end S8S10.PortOrigin.BadGroupedTerminal
