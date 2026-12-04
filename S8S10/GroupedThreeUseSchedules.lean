import S8S10.RepresentativeTraces
import S8S10.GroupedThreeUseReference
import S8S10.GroupedThreeUseTerminal
import S8S10.CoreObservation

namespace S8S10.PortOrigin.GroupedThreeUseSchedules

open GroupedThreeUseRuns (initial afterTwelve nf RawStep Framed)
open GroupedRequestMachine (Node machine implementation erase)
open ThreeUseLocalDomain (source)
open Schedule (Steps Trace Terminal MaximalRun)

private theorem initial_declared : RepresentativeFire.PortsDeclared initial :=
  .of_wellFormed (implementation.initialWF allLAPP source ThreeUseLocalDomain.closed)

private theorem specialize_step (edge : RepresentativeLift.RawFire machine g c h) :
    GroupedThreeUseRuns.RawFire g c h := by
  cases edge with
  | @fire i j a b rhs active choice =>
    exact .fire (s := ⟨i,j,a,b⟩) active (by simp [GroupedThreeUseRuns.Site.fire,choice])

private theorem specialize (run : Trace (RepresentativeLift.RawFire machine) cs g h) :
    Trace GroupedThreeUseRuns.RawFire cs g h := by
  induction run with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (specialize_step edge) ih

theorem lift_schedule (run : Trace (Fire machine) cs (graphOf initial) t) :
    ∃ h, graphOf h = t ∧ Trace GroupedThreeUseRuns.RawFire cs initial h := by
  obtain ⟨h,path,last,_⟩ := RepresentativeLift.lift_trace run rfl initial_declared
  exact ⟨h,last,specialize path⟩

/-- Every quotient schedule has a trace of the same complete charges and
    native frames. Endpoint names refer to the representatives reconstructed
    along that very schedule. -/
theorem reflect_schedule (run : Trace (Fire machine) cs (graphOf initial) t) :
    ∃ h fs, graphOf h = t ∧ cs = fs.map GroupedThreeUseReference.charge ∧
      Trace Framed fs initial h ∧ Trace (RefFire GroupedThreeUseReference.oracle) fs
        (refInit allLAPP source) ⟨erase h,fs.reverse⟩ := by
  obtain ⟨h,eq,physical⟩ := lift_schedule run
  obtain ⟨fs,charges,framed,reference⟩ := GroupedThreeUseReference.reflect_raw physical
  exact ⟨h,fs,eq,charges,framed,reference⟩

/-- At a fan step of any quotient schedule, reconstruct the particular
    producer and the actual raw sockets. The independent source table agrees
    in all four cells with the table decoded from those sockets. -/
theorem fan_step (pre : Trace (Fire machine) cs (graphOf initial) t) (step : Fire machine t c v)
    (commit : c.commit = some a) (pos : a.positive = .dupPos) (neg : a.negative = .dupNeg) :
    ∃ g h fs f child, graphOf g = t ∧ graphOf h = v ∧ Trace Framed fs initial g ∧
      Framed g f h ∧ a = f.action ∧
      ThreeUseResidualBindings.classifyEncounter fs.reverse f.positiveId f.negativeId = some child ∧
      GroupedPhysicalObservation.table g source GroupedThreeUseRuns.saved f.positiveId f.negativeId =
        ThreeUseResidualBindings.readAtEncounter fs.reverse f.positiveId f.negativeId ∧
      ∃ d, BindingChoice.select (ThreeUseResidualBindings.readAtEncounter fs.reverse f.positiveId f.negativeId) =
        some d ∧ f.action.pairing = some d := by
  obtain ⟨g,raw,last,declared⟩ := RepresentativeLift.lift_trace pre rfl initial_declared
  obtain ⟨h,edge,atEnd⟩ := RepresentativeLift.lift_step declared (last.symm ▸ step)
  have path := specialize raw
  obtain ⟨fs,_,framed,_⟩ := GroupedThreeUseReference.reflect_raw path
  obtain ⟨f,hf,paid⟩ := GroupedThreeUseRuns.histories_cover path.steps (specialize_step edge)
  have same := Option.some.inj (commit.symm.trans paid)
  obtain ⟨child,key,table,choice⟩ := GroupedThreeUseRuns.every_fan_read framed hf
    (same ▸ pos) (same ▸ neg)
  exact ⟨g,h,fs,f,child,last,atEnd,framed,hf,same,key,table,choice⟩

theorem prefix_bound (run : Steps (PhysStep machine) k (graphOf initial) t) : k ≤ 12 := by
  obtain ⟨cs,trace,rfl⟩ := run.labels
  obtain ⟨_,_,path⟩ := lift_schedule trace
  exact GroupedThreeUseRuns.prefix_le_twelve path.steps

/-- Quantifies over redexes presented by *any* representative, including
    traces which change node names or reorder wires between firings. -/
theorem every_schedule (run : MaximalRun (PhysStep machine) (graphOf initial) outcome) :
    ∃ t, outcome = some (12,t) ∧ Terminal (PhysStep machine) t ∧ readsDecorated t nf := by
  cases run with
  | infinite inf =>
    obtain ⟨t,path⟩ := inf.prefixOfLength 13
    exact False.elim (by have := prefix_bound path; omega)
  | finite path halt =>
    obtain ⟨cs,trace,len⟩ := path.labels
    obtain ⟨raw,rfl,lifted⟩ := lift_schedule trace
    have stop : Terminal RawStep raw := by
      rintro u ⟨c,edge⟩
      exact halt _ ⟨c,edge.physical⟩
    obtain ⟨h,eq,terminal,read⟩ := GroupedThreeUseRuns.every_raw_schedule (.finite lifted.steps stop)
    obtain ⟨size,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨_,by simp [← len,size],terminal,read⟩

theorem completed_cost (run : Trace (Fire machine) cs (graphOf initial) t)
    (halt : Terminal (PhysStep machine) t) : Cost.work (managerCount initial) cs = 12 := by
  obtain ⟨_,out,_⟩ := every_schedule (.finite run.steps halt)
  exact (zeroManager_trace_cost initial run).trans (Prod.mk.inj (Option.some.inj out)).1

/-- Strong convergence here includes the complete decorated graph, so any
    disconnected cells and records would also have to match. -/
theorem unique_outcome (run : MaximalRun (PhysStep machine) (graphOf initial) outcome) :
    outcome = some (12,graphOf afterTwelve) := by
  obtain ⟨t,rfl,_,_⟩ := every_schedule run
  cases run with
  | finite path halt =>
    obtain ⟨cs,trace,len⟩ := path.labels
    obtain ⟨g,rfl,raw⟩ := lift_schedule trace
    have stopped : Terminal RawStep g := by
      rintro h ⟨c,edge⟩
      exact halt _ ⟨c,edge.physical⟩
    rw [GroupedThreeUseTerminal.terminal_graph raw.steps stopped]

private theorem forget_live {B : Implementation R M} {s t : Live B}
    (run : Trace (LiveFire B) cs s t) : Trace (Fire B.toMachine) cs s.val t.val := by
  induction run with
  | nil => exact .nil
  | cons first _ ih => exact .cons first ih

private theorem stop_on_graph {B : Implementation R M} {t : Live B}
    (stop : Terminal (RunStep B) t) : Terminal (PhysStep B.toMachine) t.val := by
  rintro g ⟨c,edge⟩
  obtain ⟨u,_,live⟩ := live_admits (s := t) edge
  exact stop u ⟨c,live⟩

/-- Compare two independently chosen completed runs, with the start,
    terminal test, observation and cost of the public problem. -/
theorem exact_cost_and_result
    (physical : Trace (LiveFire implementation) cs
      (start implementation allLAPP source ThreeUseLocalDomain.closed) h)
    (halt : Terminal (RunStep implementation) h)
    (reference : Steps (RefStep GroupedThreeUseReference.oracle) u (refInit allLAPP source) r)
    (stopped : Terminal (RefStep GroupedThreeUseReference.oracle) r) :
    Cost.work (managerCount initial) cs = u ∧ u = 12 ∧
      (∀ v, readsDecorated h.val v ↔ v = nf) ∧ ReadsRoot r.net nf ∧ source.NormalFormOf nf := by
  have path : Trace (Fire machine) cs (graphOf initial) h.val := forget_live physical
  have final : Terminal (PhysStep machine) h.val := stop_on_graph halt
  obtain ⟨_,eq,_,read⟩ := every_schedule (.finite path.steps final)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨_,_,_,out,_,_,root,_⟩ := GroupedThreeUseReference.every_reference_schedule (.finite reference stopped)
  obtain ⟨count,rfl⟩ := Prod.mk.inj (Option.some.inj out)
  exact ⟨(completed_cost path final).trans count.symm,count,
    fun v => ⟨fun hv => readsDecorated.unique_core hv read,fun eq => eq ▸ read⟩,
    root,ThreeUseLocalDomain.normalizes⟩

end S8S10.PortOrigin.GroupedThreeUseSchedules
