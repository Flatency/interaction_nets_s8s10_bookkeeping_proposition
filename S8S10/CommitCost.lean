import S8S10.Problem

namespace S8S10.Refinement

open Schedule

variable {B : Implementation R M} {read : Observer R M}

theorem visible_length
    (visible : ∀ {g h : Live B} {c}, LiveFire B g c h → c.commit.isSome)
    (path : Trace (LiveFire B) cs g h) :
    (cs.filterMap Charge.commit).length = cs.length := by
  induction path with
  | nil => rfl
  | cons edge _ ih =>
    obtain ⟨action,eq⟩ := Option.isSome_iff_exists.mp (visible edge)
    simp [eq,ih]

/-- With every interaction committed and no managers, any completed physical
    schedule costs exactly the length of *any* completed reference schedule
    on the same input. The two schedules can choose different redexes. -/
theorem work_eq_reference (sim : Refinement o B read obs) (noManagers : NoExtraManagers B)
    (visible : ∀ {g h : Live B} {c}, LiveFire B g c h → c.commit.isSome)
    (closed : t.Closed) (refRun : Steps (RefStep o) u (refInit A t) r)
    (refHalt : Terminal (RefStep o) r)
    (physical : Trace (LiveFire B) cs (start B A t closed) h) (halt : Terminal (RunStep B) h) :
    Cost.work (managerCount (B.initial A t)) cs = u := by
  obtain ⟨frames,refPath,size⟩ := refRun.labels
  obtain ⟨replay,g,path,commits,related⟩ := sim.replayTrace refPath (sim.initial A t closed)
  obtain ⟨tail,last,finish,silent,_,stop⟩ := sim.finish related refHalt
  have lengthEq := congrArg List.length commits
  rw [visible_length visible path,List.length_map,size] at lengthEq
  have tailEq := visible_length visible finish
  rw [silent] at tailEq
  have equal := maximalOutcome sim.diamond (path.append finish).steps stop (.finite physical.steps halt)
  have count := congrArg Prod.fst (Option.some.inj equal)
  change cs.length = (replay ++ tail).length at count
  rw [noManagers.1 A t closed,noManagers.work_eq_length physical,count,List.length_append,lengthEq,← tailEq]
  rfl

theorem costBound_visible (sim : Refinement o B read obs) (zero : NoExtraManagers B)
    (visible : ∀ {g h : Live B} {c}, LiveFire B g c h → c.commit.isSome) :
    CostBound o B (fun _ u => u) := by
  intro A t closed u r cs h run stop physical halt
  exact Nat.le_of_eq (sim.work_eq_reference zero visible closed run stop physical halt)

end S8S10.Refinement
