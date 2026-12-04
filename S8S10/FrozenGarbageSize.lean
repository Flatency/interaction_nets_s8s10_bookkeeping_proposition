import S8S10.FrozenGarbageCost
import S8S10.CompilerUseLocations

namespace S8S10.FrozenGarbage

open Compiler
open Compiler.BinderUsePartition (Tree layout layout_spec build_layout)

def applications : Term → Nat
  | .var _ => 0
  | .lam b => applications b
  | .app f x => applications f + applications x + 1

def unusedBinders : Term → Nat
  | .var _ => 0
  | .lam b => unusedBinders b + (if (lexicalSites 0 b).length = 0 then 1 else 0)
  | .app f x => unusedBinders f + unusedBinders x

private theorem tree_wires (q : Tree Endpoint) (p : Endpoint) (balanced : q.Balanced) :
    (q.wires id p).length + 1 = 2 * q.uses.length + (if q.uses.length = 0 then 2 else 0) := by
  induction q generalizing p with
  | erase => rfl
  | leaf => rfl
  | fork n l r hl hr =>
    obtain ⟨left,right,_,bl,br⟩ := balanced
    have a := hl (.port n 1) bl
    have b := hr (.port n 2) br
    simp [Tree.wires,Tree.uses,List.length_append,Nat.ne_of_gt left,Nat.ne_of_gt right] at a b ⊢
    omega

private theorem bind_wires (s : Builder) (p : Endpoint) (xs : List Endpoint) :
    (bindTree s p xs).wires.length + 1 =
      s.wires.length + 2 * xs.length + (if xs.length = 0 then 2 else 0) := by
  have built := (build_layout id s p xs).2.2
  simp only [List.map_id] at built
  obtain ⟨uses,balanced,_⟩ := layout_spec s.next xs
  have eq := tree_wires _ p balanced
  rw [uses] at eq
  rw [built,List.length_append]
  omega

private theorem partition_uses (xs : Uses) :
    (binderSinks xs).length + (outerUses xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨i,sink⟩ := entry
    cases i <;> simp [binderSinks,outerUses,List.filterMap] at ih ⊢ <;> omega

/-- Pending free wires appear as a debit until an enclosing binder
    discharges them. The equation holds for open syntax and any placement. -/
theorem emit_wires (A : Placement) (t : Term) (path : List Branch) (sink : Endpoint) (s : Builder) :
    let out := emit A path sink s t
    out.1.wires.length + 2 * out.2.length =
      s.wires.length + 2 + 3 * applications t + 2 * unusedBinders t := by
  induction t generalizing path sink s with
  | var => simp [emit,applications,unusedBinders]
  | lam b ih =>
    let st := (s.cell .lam).link sink (.port s.next 0)
    let out := emit A (path ++ [.body]) (.port s.next 2) st b
    have body := ih (path ++ [.body]) (.port s.next 2) st
    change out.1.wires.length + 2*out.2.length = s.wires.length+1+2+3*applications b+2*unusedBinders b at body
    have bind := bind_wires out.1 (.port s.next 1) (binderSinks out.2)
    have partition := partition_uses out.2
    have uses : (binderSinks out.2).length = (lexicalSites 0 b).length := by
      unfold out
      rw [← binder_locations,← location_paths b A (path ++ [.body]) (.port s.next 2) st 0]
      simp
    rw [uses] at bind partition
    change (bindTree out.1 _ (binderSinks out.2)).wires.length + 2*(outerUses out.2).length = _
    simp only [applications,unusedBinders]
    split <;> simp_all <;> omega
  | app f x hf hx =>
    let eager := A path
    let st := (s.cell (if eager then .app else .lapp)).link sink (.port s.next (if eager then 2 else 0))
    let fn := emit A (path ++ [.fn]) (.port s.next (if eager then 0 else 2)) st f
    let arg := emit A (path ++ [.arg]) (.port s.next 1) fn.1 x
    have fcount := hf (path ++ [.fn]) (.port s.next (if eager then 0 else 2)) st
    have xcount := hx (path ++ [.arg]) (.port s.next 1) fn.1
    change fn.1.wires.length + 2*fn.2.length = s.wires.length+1+2+3*applications f+2*unusedBinders f at fcount
    change arg.1.wires.length + 2*arg.2.length = fn.1.wires.length+2+3*applications x+2*unusedBinders x at xcount
    change arg.1.wires.length + 2*(fn.2 ++ arg.2).length = _
    simp only [List.length_append,applications,unusedBinders]
    omega

theorem source_cost (closed : t.Closed) :
    (net t).wires.length = 2 + 3 * applications t + 2 * unusedBinders t := by
  have noUses := (emit_scoped t 0 allLAPP [] (.port 0 0) seed).mpr closed
  have free : (fragment t).2 = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun x mem => Nat.not_lt_zero _ (noUses x mem))
  have eq := emit_wires allLAPP t [] (.port 0 0) seed
  change (fragment t).1.wires.length + 2*(fragment t).2.length = _ at eq
  simpa [net,free,seed] using eq

/-- The cost can be predicted before translation. No scheduling, readback
    or analysis of the source's beta reductions is needed to compute it. -/
theorem cleanup_from_syntax (closed : t.Closed) (o : Oracle) (run : Schedule.MaximalRun
    (RefStep o) (startErase t) outcome) :
    ∃ u fs, outcome = some (2 + 3 * applications t + 2 * unusedBinders t,u) ∧
      u.net = ⟨[],[]⟩ ∧ Schedule.Trace (RefFire o) fs (startErase t) u ∧
        ∀ f ∈ fs, f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
  simpa only [source_cost closed] using (cleanup closed o).2 outcome run

end S8S10.FrozenGarbage
