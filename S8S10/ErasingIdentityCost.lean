import S8S10.FrozenGarbageSize
import S8S10.ErasingIdentityPrefix

namespace S8S10.PortOrigin.ErasingIdentityCost

open ErasingIdentityPrefix
open FrozenGarbage (applications unusedBinders)
open Compiler
open Schedule (Steps)
open FrozenHeadBeta (rotated)

private def weight (a : Tag) := a.aux.length + 1
private def ports (g : Net Tag) := (g.nodes.map fun x => weight x.2).sum

private theorem incidence (wf : g.WellFormed nativeSignature boundary) :
    2 * g.wires.length = boundary.length + ports g := by
  have eq := (ContractInventory.declared_ends wf).length_eq
  simpa [ports,weight,FanNativeWires.ends,Net.portList,List.length_flatMap,List.map_const',
    Function.comp_def,nativeSignature,Nat.mul_comm] using eq

/-- Compute the change in physical wire count from the two consumed cells
    and the RHS alone; the surrounding graph can contain cycles or sharing. -/
private theorem balance (wf : g.WellFormed nativeSignature boundary)
    (active : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs) :
    2 * (contract nativeSignature g i j a b rhs).wires.length + weight a + weight b =
    2 * g.wires.length + ports rhs := by
  have left := incidence wf
  have right := incidence (contract_wellFormed wf active typed)
  have before := ((ContractInventory.ordered (ReachableNodeIds.of_wellFormed wf) active).map
      (fun v => weight v.2)).sum_nat
  change ports g = weight a + (weight b +
      ((ContractInventory.residents i j g).map (fun v => weight v.2)).sum) at before
  have out : ports (contract nativeSignature g i j a b rhs) =
        ((ContractInventory.residents i j g).map (fun v => weight v.2)).sum + ports rhs := by
    change (((ContractInventory.residents i j g) ++
      rhs.nodes.map (fun (v : Nat × Tag) => (g.nextId+v.1,v.2))).map
      (fun (v : Nat × Tag) => weight v.2)).sum = _
    simp [ports,List.map_map,Function.comp_def,List.sum_append_nat]
  omega

theorem start_wires (ct : t.Closed) :
    (ErasingIdentityPrefix.start t).net.wires.length = 8 + 3 * applications t + 2 * unusedBinders t := by
  let header := (rootFragment allLAPP (.app (.lam I) (.var 0))).1
  let arg := emit allLAPP [.arg] (.port 1 1) header t
  have scope := (emit_scoped t 0 allLAPP [.arg] (.port 1 1) header).mpr ct
  have free : arg.2 = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun x mem => Nat.not_lt_zero _ (scope x mem))
  have count := FrozenGarbage.emit_wires allLAPP t [.arg] (.port 1 1) header
  change arg.1.wires.length + 2 * arg.2.length = 6 + 2 + _ + _ at count
  change arg.1.wires.reverse.length = _
  simpa [free] using count

/-- The four root interactions leave two wires for the resulting identity
    and precisely the isolated suspension's wire budget for the discarded argument. -/
theorem after_wires (ct : t.Closed) :
    (after t).net.wires.length = 4 + 3 * applications t + 2 * unusedBinders t := by
  let r := (nativeRhs false .lapp .nfrcNeg).getD default
  let b := (nativeRhs false .lam .app).getD default
  have wf : (ErasingIdentityPrefix.start t).net.WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed _ _ (show (source t).Closed from ⟨Nat.zero_lt_succ _,ct⟩)
  have closed : (source t).Closed := ⟨Nat.zero_lt_succ _,ct⟩
  let o : Oracle := fun _ _ _ => false
  have steps := FrozenHeadBeta.two_firings o closed
  have w1 := steps.1.wellFormed wf
  have w2 := steps.2.wellFormed w1
  have w3 := (spreadStep o ct).wellFormed w2
  have d1 := balance wf (FrozenHeadBeta.rotation_active I t) (nativeRhs_valid _ _ false r rfl)
  have d2 := balance w1 (FrozenHeadBeta.beta_active closed) (nativeRhs_valid _ _ false b rfl)
  have d3 := balance w2 (spread_active ct) (nativeRhs_valid _ _ false spreadPatch rfl)
  have d4 := balance w3 (cancel_active ct) (nativeRhs_valid _ _ false cancelPatch rfl)
  change 2*(rotated I t).net.wires.length + 3 + 2 = 2*(ErasingIdentityPrefix.start t).net.wires.length + 5 at d1
  change 2*(beta t).net.wires.length + 3 + 3 = 2*(rotated I t).net.wires.length + 0 at d2
  change 2*(spread t).net.wires.length + 3 + 2 = 2*(beta t).net.wires.length + 7 at d3
  change 2*(after t).net.wires.length + 2 + 2 = 2*(spread t).net.wires.length + 0 at d4
  have before := start_wires ct
  omega

/-- Every erasure-only suffix pays the syntactic budget in steps or retains
    the corresponding wires. This holds at every finite intermediate state. -/
theorem suffix_balance (ct : t.Closed) (erase : ErasureRegion.OnlyErasing (after t).net)
    (path : Steps (RefStep o) n (after t) u) :
    u.net.wires.length + n = 4 + 3 * applications t + 2 * unusedBinders t := by
  have wf : (ErasingIdentityPrefix.start t).net.WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed _ _ (show (source t).Closed from ⟨Nat.zero_lt_succ _,ct⟩)
  have afterWF := reference_wellFormed (trace o ct).steps wf
  exact (ErasureRegion.wire_balance afterWF erase path).trans (after_wires ct)

end S8S10.PortOrigin.ErasingIdentityCost
