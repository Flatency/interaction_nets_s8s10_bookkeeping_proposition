import S8S10.ContractPolarity
import S8S10.ReachableNodeIds

namespace S8S10

/-- Replacing an active pair by any well-formed open patch preserves the
    full interface, linear use of every port and pin, and wire polarities. -/
theorem contract_wellFormed {g rhs : Net α} (input : g.WellFormed sig boundary)
    (active : ActiveAt sig g i j a b) (typed : ValidRHS sig a b rhs) :
    (contract sig g i j a b rhs).WellFormed sig boundary := by
  let out := contract sig g i j a b rhs
  have ids := ReachableNodeIds.contract_nodup sig g rhs i j a b
    (ReachableNodeIds.of_wellFormed input) (ReachableNodeIds.of_wellFormed typed)
  have inventory := ContractInventory.contract_ends input active typed
  have keys := ContractInventory.keys_nodup sig boundary out ids
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem]
  exact ⟨⟨⟨ids,inventory.nodup_iff.mpr keys⟩,
    fun entry h => inventory.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) h)⟩,
    ContractPolarity.contract_polarized input active typed⟩

theorem RefFire.wellFormed (step : RefFire o s f r) (wf : s.net.WellFormed nativeSignature boundary) :
    r.net.WellFormed nativeSignature boundary := by
  cases step with
  | fire enabled rhs => exact contract_wellFormed wf enabled (nativeRhs_valid _ _ _ _ rhs)

theorem reference_wellFormed (path : Schedule.Steps (RefStep o) k s r)
    (wf : s.net.WellFormed nativeSignature boundary) : r.net.WellFormed nativeSignature boundary := by
  induction path with
  | nil => exact wf
  | cons edge _ ih => exact ih (edge.choose_spec.wellFormed wf)

theorem reference_compiled_wellFormed (closed : t.Closed)
    (path : Schedule.Steps (RefStep o) k (refInit A t) r) : r.net.WellFormed nativeSignature [.neg] :=
  reference_wellFormed path (compileRoot_wellFormed A t closed)

theorem RepresentativeLift.RawFire.wellFormed {B : Machine R M} (step : RawFire B g c h)
    (wf : g.WellFormed (cellSignature R M) boundary) : h.WellFormed (cellSignature R M) boundary := by
  cases step with
  | fire enabled rule => exact contract_wellFormed wf enabled (B.typed _ _ _ rule)

/-- Lift an arbitrary quotient schedule from a chosen well-formed
    representative while preserving its boundary at every contraction. -/
theorem physical_wellFormed {B : Machine R M} (path : Schedule.Steps (PhysStep B) k s t)
    (atSource : graphOf g = s) (wf : g.WellFormed (cellSignature R M) boundary) :
    ∃ h, graphOf h = t ∧ h.WellFormed (cellSignature R M) boundary := by
  induction path generalizing g with
  | nil => exact ⟨g,atSource,wf⟩
  | cons edge _ ih =>
    obtain ⟨c,step⟩ := edge
    obtain ⟨h,fired,rep⟩ := RepresentativeLift.lift_step (.of_wellFormed wf) (atSource.symm ▸ step)
    exact ih rep (fired.wellFormed wf)

theorem Live.has_wellFormed {B : Implementation R M} (s : Live B) :
    ∃ g, graphOf g = s.val ∧ g.WellFormed (cellSignature R M) [.neg] := by
  obtain ⟨A,t,k,closed,path⟩ := s.property
  exact physical_wellFormed path rfl (B.initialWF A t closed)

end S8S10
