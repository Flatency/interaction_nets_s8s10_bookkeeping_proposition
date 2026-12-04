import S8S10.RepresentativeLift
import S8S10.DeclaredContraction

namespace S8S10.RepresentativeLift

open RepresentativeFire (PortsDeclared contract_declared)
open Schedule (Trace)

theorem RawFire.declared {B : Machine R M} (edge : RawFire B g c h)
    (input : PortsDeclared g) : PortsDeclared h := by
  cases edge with
  | fire enabled choice =>
    exact contract_declared _ _ _ _ _ _ _ input (.of_wellFormed (B.typed _ _ _ choice))

/-- Replay a quotient trajectory from the specified representation. Each
    successor provides the fresh-name context for the following step. -/
theorem lift_trace {B : Machine R M} (run : Trace (Fire B) cs s t)
    {g : Net (Cell R M)} (start : graphOf g = s) (declared : PortsDeclared g) :
    ∃ h, Trace (RawFire B) cs g h ∧ graphOf h = t ∧ PortsDeclared h := by
  induction run generalizing g with
  | nil => exact ⟨g,.nil,start,declared⟩
  | cons step _ ih =>
    obtain ⟨u,first,same⟩ := lift_step declared (start.symm ▸ step)
    obtain ⟨h,path,last,ok⟩ := ih same (first.declared declared)
    exact ⟨h,.cons first path,last,ok⟩

theorem raw_trace_iff {B : Machine R M} {g : Net (Cell R M)} (declared : PortsDeclared g) :
    Trace (Fire B) cs (graphOf g) t ↔ ∃ h, Trace (RawFire B) cs g h ∧ graphOf h = t := by
  constructor
  · intro run
    obtain ⟨h,raw,eq,_⟩ := lift_trace run rfl declared
    exact ⟨h,raw,eq⟩
  · rintro ⟨h,raw,rfl⟩
    induction raw with
    | nil => exact .nil
    | cons edge _ ih => exact .cons edge.graph (ih (edge.declared declared))

end S8S10.RepresentativeLift
