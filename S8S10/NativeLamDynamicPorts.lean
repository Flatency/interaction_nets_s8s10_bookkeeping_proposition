import S8S10.NativeLamIdentityPorts
import S8S10.NativeKeyedReadCore
import S8S10.NativeRetainedFanNamesCore
import S8S10.PassiveReadNormal

/-! Actual LAM-copy branch entry at any defined routed entrance, including
an old consumed auxiliary. Direct entry at the old owner principal is
excluded by the real active wire and the router's undefined principal case. -/
namespace S8S10.PortOrigin.NativeLamDynamicPorts

open NativeLamCopyPorts (lambdaCopy)
open FanNativeWires (route)
open NativeBalancedFanRead (rawMove action)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)

private theorem pair_ne (edge : RefFire o r f u) : f.positiveId ≠ f.negativeId := by
  cases edge with
  | fire active patch => exact active.1

/-- A request auxiliary routes to its selected new lambda. Only the actual
route of the entrance is required; that entrance need not survive unchanged. -/
theorem request_route_mate (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool)
    (wire : r.net.HasWire e (.port f.negativeId (b.toNat + 1)))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e') :
    Readback.mate u.net e' = some (.port (f.before.nextId + b.toNat) 0) := by
  apply ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed (edge.wellFormed wf))
  apply NativeLamIdentityPorts.routed_wire edge act wf wire transport
  have ne := pair_ne edge
  cases b <;> simp [route,Ne.symm ne]

/-- The old request pushes its real retained key; its routed entrance in
the actual contractum directly exposes the selected copied lambda. -/
theorem request_route_layers (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool)
    (wire : r.net.HasWire e (.port f.negativeId (b.toNat + 1)))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (ctx : Context (Option ForkKey)) :
    rawMove r.net (labelKey r) e ctx =
      (.follow (.port f.negativeId 0),push (labelKey r f.negativeId .dupNeg) b ctx) ∧
    rawMove u.net (labelKey u) e' ctx =
      (.abstraction (f.before.nextId + b.toNat),ctx) := by
  have oldMate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
  have oldLabel := (NativeLamIdentityPorts.old_labels edge act wf).2
  have newMate := request_route_mate edge act wf b wire transport
  have newLabel := (NativeLamCopyPorts.installed_labels edge act wf b).1
  constructor
  · cases b <;> simp only [rawMove,oldMate,oldLabel,Option.map_some] <;> rfl
  · simp only [rawMove,newMate,newLabel,Option.map_some,action,NativeOrdinaryComponentRead.classify]

/-- Uniqueness of the old principal mate forces any direct read of the
consumed lambda principal to originate at the consumed request principal.
That entrance has no LAM-copy route. -/
theorem owner_principal_unrouted (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (mate : Readback.mate r.net e = some (.port f.positiveId 0)) :
    route .lam f.positiveId f.negativeId f.before.nextId e = none := by
  have regular := FanNativeWires.Regular.of_wellFormed wf
  have principal := NativeLamIdentityPorts.old_principal_mate edge act wf
  have left := ReadbackSockets.mate_of_wire regular
    ((PassiveReadNormal.mate_wire mate).elim Or.inr Or.inl)
  have right := ReadbackSockets.mate_of_wire regular
    ((PassiveReadNormal.mate_wire principal).elim Or.inr Or.inl)
  have same : e = .port f.negativeId 0 := Option.some.inj (left.symm.trans right)
  rw [same]
  have ne := pair_ne edge
  simp [route,Ne.symm ne]

end S8S10.PortOrigin.NativeLamDynamicPorts
