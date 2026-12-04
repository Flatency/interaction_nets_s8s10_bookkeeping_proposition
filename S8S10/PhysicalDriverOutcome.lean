import S8S10.SourceTableDriverCriterion

namespace S8S10.PortOrigin.PhysicalDriverOutcome

open Schedule (Trace Steps Terminal)
open FrontCopyMachine (implementation machine)
open GroupedRequestMachine (init Node)
open FrontCopyFanHistory (compareRequests)
open SourceTableDriverCriterion (DriverSound)
open AmbientResultCertificate (exists_verify_iff)

abbrev startGraph (A : Placement) (t : Term) := graphOf (init A t)

/-- Actual terminal correctness at a single input and placement, including
    every complete physical schedule. -/
def Sound (A : Placement) (t : Term) : Prop := ∀ {cs h},
  Trace (Fire machine) cs (startGraph A t) h → Terminal (PhysStep machine) h →
  ∃ v, AmbientCopySpec.physical h v ∧ t.NormalFormOf v

theorem forget {s u : Live implementation} (path : Trace (LiveFire implementation) cs s u) :
    Trace (Fire machine) cs s.val u.val := by
  induction path with
  | nil => exact .nil
  | cons step _ ih => exact .cons step ih

/-- Recover the exact driver budget and the physical meaning of its endpoint
    from any completed quotient trace. Node allocations and frame order may
    differ between the two runs. -/
theorem drive (ct : t.Closed) (path : Trace (Fire machine) cs (startGraph A t) h)
    (halt : Terminal (PhysStep machine) h) : ∃ r,
    ReferenceDriver.finish? compareRequests cs.length (refInit A t) = some r ∧
    Steps (RefStep compareRequests) cs.length (refInit A t) r ∧
    ∀ v, AmbientCopySpec.physical h v ↔ AmbientCopySpec.reference.denotes r v := by
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨z,eq,path'⟩ := GroupedChurchCounterexample.lift_trace (B := implementation) path (start implementation A t ct) rfl
  have stop : Terminal (RunStep implementation) z := fun next ⟨c,one⟩ =>
    halt next.val ⟨c,eq ▸ (show Fire machine z.val c next.val from one)⟩
  obtain ⟨fs,u,steps,paid,related⟩ := sim.project (sim.initial A t ct) path'
  have len := congrArg List.length paid
  rw [Refinement.visible_length (B := implementation) (fun one => FrontCopyMachine.commit_visible one) path',List.length_map] at len
  obtain ⟨r,found,done_,obs⟩ := sim.drive_of_halt FrontCopyMachine.commit_visible (sim.initial A t ct)
    (len.symm ▸ steps.steps) (sim.terminal_reflects related stop)
  exact ⟨r,found,done_,fun v => (eq ▸ sim.observe related stop v).trans (obs v)⟩

/-- Conversely realize a completed native run with exactly as many physical
    interactions and an identical terminal observation. -/
theorem realize (ct : t.Closed) (run : Steps (RefStep compareRequests) n (refInit A t) r)
    (halt : Terminal (RefStep compareRequests) r) : ∃ cs h,
    Trace (Fire machine) cs (startGraph A t) h ∧ cs.length = n ∧
    Terminal (PhysStep machine) h ∧ ∀ v, AmbientCopySpec.physical h v ↔ AmbientCopySpec.reference.denotes r v := by
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨g,edges,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial A t ct) run
  obtain ⟨cs,real,len⟩ := edges.labels
  have terminal := sim.coupled_halt FrontCopyMachine.commit_visible rel halt
  refine ⟨cs,g.val,forget real,len,?_,sim.observe rel terminal⟩
  rintro h ⟨c,one⟩
  obtain ⟨u,_,step⟩ := live_admits (s := g) one
  exact terminal u ⟨c,step⟩

/-- No coverage assumption: this equivalence connects the terminal-soundness
    obligation of the public criterion to the actual retained-record observer. -/
theorem driver_iff (ct : t.Closed) : DriverSound A t ↔ Sound A t := by
  constructor
  · intro valid cs h path halt
    obtain ⟨r,found,steps,obs⟩ := drive ct path halt
    obtain ⟨v,depth,moves,hit⟩ := valid found
    obtain ⟨_,read,nf⟩ := (exists_verify_iff ct steps).mp ⟨depth,moves,hit⟩
    exact ⟨v,(obs v).mpr read,nf⟩
  · intro valid k r found
    obtain ⟨⟨n,_,run⟩,halt⟩ := ReferenceDriver.sound found
    obtain ⟨cs,h,path,_,terminal,obs⟩ := realize ct run halt
    obtain ⟨v,read,nf⟩ := valid path terminal
    exact ⟨v,(exists_verify_iff ct run).mpr ⟨halt,(obs v).mp read,nf⟩⟩

end S8S10.PortOrigin.PhysicalDriverOutcome
