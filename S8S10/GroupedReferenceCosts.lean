import S8S10.CommitCost
import S8S10.GroupedRefinement
import S8S10.PhysicalCosts

namespace S8S10.PortOrigin.GroupedRequestMachine

variable {read : Observer Record Empty}

theorem commit_visible {g h : Live implementation} (edge : LiveFire implementation g c h) : c.commit.isSome := by
  exact (GroupedReferenceProjection.physical_visible edge).1

/-- With a refinement, this candidate meets the identity bound on counted
    interactions for independent completed reference and physical schedules. -/
theorem cost_of_refinement (sim : Refinement o implementation read obs) :
    CostBound o implementation (fun _ u => u) :=
  sim.costBound_visible no_managers commit_visible

theorem linear_of_refinement (sim : Refinement o implementation read obs) : LinearAmortized o implementation := by
  refine ⟨1,(cost_of_refinement sim).weaken ?_⟩
  intro n u
  simp [Cost.linear]

end S8S10.PortOrigin.GroupedRequestMachine

namespace S8S10.PortOrigin.GroupedRefinement

open GroupedRequestMachine (Record implementation erase)

/-- Compare the actual committed bit directly with the independent binding
    predicate, using the two principals at a matched reachable prefix. -/
def CorrectAtFans (meaning : Paired) (o : Oracle) : Prop :=
  ∀ {A t fs raw}, t.Closed → CoupledPrefix o A t fs raw → ∀ i j p n,
    ActiveAt (cellSignature Record Empty) raw i j (.core .dupPos p) (.core .dupNeg n) →
    ∀ d, GroupedRequestOrigins.decision .dupPos .dupNeg p n = some d →
      (d = true ↔ meaning ⟨erase raw,fs.reverse⟩ i j)

theorem correctAtFans_iff (answers : Answers meaning o) : CorrectAtFans meaning o ↔ FanCorrect o := by
  have native {g : Net GroupedRequestMachine.Node} {i j : Nat} {p n : Record}
      (pair : ActiveAt (cellSignature Record Empty) g i j (.core .dupPos p) (.core .dupNeg n)) :
      ActiveAt nativeSignature (erase g) i j .dupPos .dupNeg :=
    ⟨pair.1,List.mem_map.mpr ⟨_,pair.2.1,rfl⟩,List.mem_map.mpr ⟨_,pair.2.2.1,rfl⟩,pair.2.2.2⟩
  constructor
  · intro correct A t fs raw ht pre i j p n pair d answer
    have same := (correct ht pre i j p n pair d answer).trans
      (answers ht pre.reference.steps (native pair)).symm
    cases d <;> cases eq : o ⟨erase raw,fs.reverse⟩ i j <;> simp_all
  · intro correct A t fs raw ht pre i j p n pair d answer
    rw [correct ht pre i j p n pair d answer]
    exact answers ht pre.reference.steps (native pair)

/-- For the grouped implementation these semantic and structural obligations
    suffice for the public specification at the exact identity cost bound. -/
theorem meets_of_binding (base : ReferenceAdequate meaning o) (binding : CorrectAtFans meaning o)
    (wiring : Wiring) (diamond : Schedule.Diamond (RunStep implementation)) :
    MeetsSpec meaning o implementation interpretation readsDecorated (fun _ u => u) := by
  let sim := build ((correctAtFans_iff base.answers).mp binding) wiring diamond
  exact ⟨base,GroupedRequestMachine.cost_of_refinement sim,sim,
    fun _ _ rel => Coupled.represents rel,fun _ _ _ _ _ step => step⟩

/-- Only the two semantic obligations remain. Typing supplies the
    wiring, and disjoint contractions commute in the full graph quotient. -/
theorem meets (base : ReferenceAdequate meaning o) (binding : CorrectAtFans meaning o) :
    MeetsSpec meaning o implementation interpretation readsDecorated (fun _ u => u) :=
  meets_of_binding base binding Live.has_wellFormed (PhysicalSquare.live_diamond implementation)

/-- With a record-sensitive observer, adequacy, local fan correctness and
    terminal interpretation are separate obligations. Optional output
    expansion is not a step of this physical execution. -/
theorem meets_with_observation {read : Observer Record Empty} (base : ReferenceAdequate meaning o obs)
    (binding : CorrectAtFans meaning o) (agreement : TerminalAgreement o read obs) :
    MeetsSpec meaning o implementation interpretation read (fun _ u => u) obs := by
  let sim := buildWithObservation ((correctAtFans_iff base.answers).mp binding)
    Live.has_wellFormed (PhysicalSquare.live_diamond implementation) agreement
  exact ⟨base,GroupedRequestMachine.cost_of_refinement sim,sim,
    fun _ _ rel => Coupled.represents rel,fun _ _ _ _ _ step => step⟩

end S8S10.PortOrigin.GroupedRefinement
