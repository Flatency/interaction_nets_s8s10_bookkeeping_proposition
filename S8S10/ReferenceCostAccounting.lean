import S8S10.StructuralReferenceSchedules

namespace S8S10.PortOrigin.ReferenceCostAccounting

open Schedule (Trace Terminal MaximalRun)

/-- Count interactions that do not commit a backbone interaction. They are
    charged even if they create and erase no extra cell. -/
def managementSteps (cs : List Charge) := cs.countP (fun c => c.commit.isNone)

theorem count (cs : List Charge) : cs.length = (cs.filterMap Charge.commit).length + managementSteps cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : c.commit <;> simp [managementSteps,h] at * <;> omega

theorem work (m : Nat) (cs : List Charge) :
    Cost.work m cs = (cs.filterMap Charge.commit).length + managementSteps cs + m + (cs.map Charge.managers).sum := by
  unfold Cost.work Cost.ofRun
  have h := count cs
  omega

/-- A completed physical schedule has exactly the reference cost plus the
    management interactions and all allocated manager cells. The accounting
    holds for every schedule refining this input's oracle and uses the
    actual list of charges, including allocations on committed steps. -/
theorem all_charges {B : Implementation L M} {phys : Observer L M} {u : Live B} (sim : Refinement o B phys obs)
    (ct : t.Closed) (ref : Trace (RefFire o) fs (refInit A t) r) (halt : Terminal (RefStep o) r)
    (path : Trace (LiveFire B) cs (start B A t ct) u) (stop : Terminal (RunStep B) u) :
    (cs.filterMap Charge.commit).Perm (fs.map Frame.action) ∧
    Cost.work (managerCount (B.initial A t)) cs =
      fs.length + managementSteps cs + managerCount (B.initial A t) + (cs.map Charge.managers).sum := by
  obtain ⟨ds,z,replay,end_,_,commit⟩ := StructuralReferenceSchedules.replay sim (sim.initial A t ct) ref halt
  have perm := (PhysicalSquare.same_cost path replay stop end_ 0).2.1.filterMap Charge.commit
  rw [commit] at perm
  exact ⟨perm,by rw [work,perm.length_eq,List.length_map]⟩

/-- A conditional acceptance test for any implementation and any declared
    cost function. The term need not normalize a priori. Its one genuine
    reference halt is a witness shared by all maximal physical schedules. -/
theorem budget {B : Implementation L M} {phys : Observer L M} (sim : Refinement o B phys obs) (bound : CostBound o B F)
    (ct : t.Closed) (ref : Trace (RefFire o) fs (refInit A t) r) (halt : Terminal (RefStep o) r) :
    ∃ cs z, Trace (LiveFire B) cs (start B A t ct) z ∧ Terminal (RunStep B) z ∧
      (∀ v, phys z.val v ↔ obs.denotes r v) ∧
      (∀ {out}, MaximalRun (RunStep B) (start B A t ct) out → out = some (cs.length,z)) ∧
      (∀ ds u, Trace (LiveFire B) ds (start B A t ct) u → Terminal (RunStep B) u →
        fs.length + managementSteps ds + managerCount (B.initial A t) + (ds.map Charge.managers).sum ≤
          F (compileRoot A t).nodes.length fs.length) := by
  obtain ⟨cs,z,path,stop,rel,_⟩ := StructuralReferenceSchedules.replay sim (sim.initial A t ct) ref halt
  refine ⟨cs,z,path,stop,sim.observe rel stop,fun run => PhysicalSquare.maximal path.steps stop run,?_⟩
  intro ds u tr end_
  rw [← (all_charges sim ct ref halt tr end_).2]
  exact bound A t ct _ r ds u ref.steps halt tr end_

end S8S10.PortOrigin.ReferenceCostAccounting
