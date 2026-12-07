import S8S10.NativeAnnSelectedAt

namespace S8S10.PortOrigin.NativeAnnSelectedAtRegression
open NativeBalancedFanRead (rawMove)
open NativeReadCorridorObservation (Visit Visible)
open NativeAnnSelectedAt (appView visit_selected)
open NativeKeyedBetaFrontier (SelectedAt)
open NativeRetainedFanNames (labelKey)

-- The pair's false positive auxiliary connects to its true negative
-- auxiliary. The APP survives; the old APP-result entrance does not.
private def net : Net Tag := ⟨[(1,.dupPos),(2,.dupNeg),(3,.app),(4,.eraPos),(5,.eraPos)],
  [(.pin 0,.port 2 1),(.port 1 0,.port 2 0),(.port 1 1,.port 2 2),
   (.port 1 2,.port 3 2),(.port 4 0,.port 3 0),(.port 5 0,.port 3 1)]⟩
private def oracle : Oracle := fun _ _ _ => true
private def r : RefState := ⟨net, []⟩
private def f := frameOf oracle r 1 2 .dupPos .dupNeg
private def s : RefState := ⟨NativeAnnSplice.after net 1 2,[f]⟩
private theorem wf : r.net.WellFormed nativeSignature [.neg] := by
  unfold Net.WellFormed
  decide +kernel
private theorem fire : RefFire oracle r f s := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

/-- The crossed fixture checks the four-hop case, including a physically
different APP entrance. This is a valid native net, not claimed compiled. -/
theorem crossed_entrance (st : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    SelectedAt r.net (labelKey r) 3 5 st (.pin 0) [] st (.port 1 2) ∧
    SelectedAt s.net (labelKey s) 3 1 st (.pin 0) [] st (.pin 0) ∧
    (1,.dupPos) ∉ s.net.nodes := by
  have skip := NativeAnnLayerAdapter.skip_four (g := r.net) (oldKey := labelKey r)
    (i := 1) (j := 2) (b := false) (e := .pin 0) rfl rfl rfl rfl rfl rfl st
  have atApp : Visit (rawMove r.net (labelKey r)) (appView 3) 0 (.port 1 2,st) [] [] (.port 1 2,st) :=
    .here rfl
  have old := atApp.through (show Visible (appView 3) from trivial) skip
  exact ⟨visit_selected rfl old, .here rfl, by decide +kernel⟩

theorem crossed_alignment (st : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    (∃ fuel q, SelectedAt r.net (labelKey r) 3 fuel st (.pin 0) [] st q) ↔
    (∃ fuel q, SelectedAt s.net (labelKey s) 3 fuel st (.pin 0) [] st q) :=
  NativeAnnSelectedAt.fire_iff_selected wf fire rfl rfl rfl rfl

end S8S10.PortOrigin.NativeAnnSelectedAtRegression
