import S8S10.ErasureRegion
import S8S10.ReferenceDriver
import S8S10.ContractWellFormed

namespace S8S10.ErasureRegion

open Schedule

private def weight (a : Tag) : Nat := a.aux.length + 1

private def ports (g : Net Tag) := (g.nodes.map fun v => weight v.2).sum

private theorem incidence (wf : g.WellFormed nativeSignature boundary) :
    2 * g.wires.length = boundary.length + ports g := by
  have eq := (ContractInventory.declared_ends wf).length_eq
  simpa [ports,weight,FanNativeWires.ends,Net.portList,List.length_flatMap,List.map_const',
    Function.comp_def,nativeSignature,Nat.mul_comm] using eq

/-- Each eraser interaction consumes one wire, even when the old
    auxiliary sockets were joined directly. No reachability is required. -/
theorem wire_decrease (wf : r.net.WellFormed nativeSignature boundary) (step : RefFire o r f u)
    (erase : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg) :
    u.net.wires.length + 1 = r.net.wires.length := by
  have left := incidence wf
  have right := incidence (step.wellFormed wf)
  cases step with
  | @fire i j a b rhs live selected =>
    change a = .eraPos ∨ b = .eraNeg at erase
    have budget (bit : Bool) : (nativeRhs bit a b).all (fun p => decide (ports p + 2 = weight a + weight b)) := by
      cases a <;> cases b <;> cases bit <;> first | decide +kernel | simp_all
    have localCost := budget (o r i j)
    rw [selected] at localCost
    have invoice : ports rhs + 2 = weight a + weight b := of_decide_eq_true localCost
    have before := ((ContractInventory.ordered (ReachableNodeIds.of_wellFormed wf) live).map
      (fun v => weight v.2)).sum_nat
    change ports r.net = weight a + (weight b +
      ((ContractInventory.residents i j r.net).map (fun v => weight v.2)).sum) at before
    have after_ : ports (contract nativeSignature r.net i j a b rhs) =
        ((ContractInventory.residents i j r.net).map (fun v => weight v.2)).sum + ports rhs := by
      change (((ContractInventory.residents i j r.net) ++
        rhs.nodes.map (fun (v : Nat × Tag) => (r.net.nextId+v.1,v.2))).map
        (fun (v : Nat × Tag) => weight v.2)).sum = _
      simp [ports,List.map_map,Function.comp_def,List.sum_append_nat]
    change 2 * (contract nativeSignature r.net i j a b rhs).wires.length =
      boundary.length + ports (contract nativeSignature r.net i j a b rhs) at right
    change (contract nativeSignature r.net i j a b rhs).wires.length + 1 = r.net.wires.length
    omega

theorem wire_balance (wf : r.net.WellFormed nativeSignature boundary) (only : OnlyErasing r.net)
    (pre : Steps (RefStep o) n r u) : u.net.wires.length + n = r.net.wires.length := by
  induction pre with
  | nil => simp
  | cons edge _ ih =>
    obtain ⟨f,one⟩ := edge
    have nextWF := one.wellFormed wf
    have rest := ih nextWF (preserve wf only one)
    have charge := wire_decrease wf one (by cases one with | fire live _ => exact only _ _ _ _ live)
    omega

theorem terminates (wf : r.net.WellFormed nativeSignature boundary) (only : OnlyErasing r.net) (o : Oracle) :
    (∃ u, ReferenceDriver.finish? o r.net.wires.length r = some u) ∧
    ∀ out, MaximalRun (RefStep o) r out →
      ∃ n u, out = some (n,u) ∧ n ≤ r.net.wires.length ∧ Terminal (RefStep o) u := by
  have bound n u (pre : Steps (RefStep o) n r u) : n ≤ r.net.wires.length := by
    have := wire_balance wf only pre
    omega
  refine ⟨ReferenceDriver.finish_of_bound bound,?_⟩
  intro out run
  cases run with
  | finite path stop => exact ⟨_,_,rfl,bound _ _ path,stop⟩
  | infinite seq =>
    obtain ⟨u,pre⟩ := seq.prefixOfLength (r.net.wires.length + 1)
    have := bound _ _ pre
    omega

end S8S10.ErasureRegion
