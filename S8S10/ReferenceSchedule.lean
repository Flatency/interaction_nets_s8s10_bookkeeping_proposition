import S8S10.AllOrdersExample

namespace S8S10.ReferenceSchedule

/-- Choose the first enabled pair from the same enumeration at every step.
    Return a state only after exactly the requested number of firings. -/
def run (o : Oracle) : Nat → RefState → Option RefState
  | 0,r => some r
  | k+1,r => (AllOrdersExample.children o r).head?.bind (run o k)

theorem legal (hit : run o n s = some t) : Schedule.Steps (RefStep o) n s t := by
  induction n generalizing s with
  | zero => cases hit; exact .nil
  | succ k ih =>
    obtain ⟨u,head,tail⟩ := Option.bind_eq_some_iff.mp hit
    exact .cons (AllOrdersExample.mem_children.mp (List.mem_of_mem_head? head)) (ih tail)

end S8S10.ReferenceSchedule
