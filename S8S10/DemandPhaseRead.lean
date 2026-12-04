import S8S10.DemandPhaseColor
import S8S10.PassiveReadNormal

namespace S8S10.DemandPhase

open PassiveReadNormal (EagerRegion label_live geometry)

private theorem Coloring.along (c : Coloring g) (wire : g.HasWire u v) :
    c.color u = c.color v :=
  wire.elim (c.wires u v) (fun reverse => (c.wires v u reverse).symm)

/-- Every finite read starting on the demanded side stays there. In
    particular it never traverses a frozen application, even if other
    components still contain LAPP or part of a demand wave. -/
theorem hot_region (c : Coloring g) (fuel : Nat) (sink : Endpoint) (hot : c.color sink = true) :
    EagerRegion g fuel sink := by
  induction fuel generalizing sink with
  | zero => trivial
  | succ k ih =>
    have geom := geometry g sink
    cases how : Readback.view g sink <;> simp only [how] at geom <;> simp only [EagerRegion,how]
    case abstraction =>
      cases geom with
      | lam tag wire =>
        have atPorts := c.ports _ _ (label_live tag)
        apply ih
        exact (atPorts 2).trans ((atPorts 0).symm.trans ((c.along wire).symm.trans hot))
    case follow =>
      cases geom with
      | follow tag wire =>
        have atPorts := c.ports _ _ (label_live tag)
        have onFan := (c.along wire).symm.trans hot
        rw [atPorts] at onFan
        apply ih
        exact (atPorts 0).trans onFan
    case application =>
      cases geom with
      | app tag wire =>
        have atPorts := c.ports _ _ (label_live tag)
        have nodeHot := (atPorts 2).symm.trans ((c.along wire).symm.trans hot)
        exact ⟨⟨_,rfl⟩,ih _ ((atPorts 0).trans nodeHot),ih _ ((atPorts 1).trans nodeHot)⟩
      | lapp tag wire =>
        have node := label_live tag
        have frozen := (c.ports _ _ node 0).trans (c.allowed _ _ node rfl)
        have heated := (c.along wire).symm.trans hot
        exact False.elim (Bool.false_ne_true (frozen.symm.trans heated))

theorem normal_of_colored (colored : Colored g) (passive : NoActivePair nativeSignature g)
    (root : ReadsRoot g v) : v.normal = true := by
  obtain ⟨c⟩ := colored
  obtain ⟨k,read⟩ := root
  exact PassiveReadNormal.region_normal passive (hot_region c k (.pin 0) c.pin) read

end S8S10.DemandPhase
