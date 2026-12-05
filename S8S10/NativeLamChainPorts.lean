import S8S10.NativeLamIdentityPorts
import S8S10.NativeKeyedReadCore

/-! The local physical boundary for following a retained lambda chain after
one real LAM-copy firing. This module only routes wires and reader layers. -/
namespace S8S10.PortOrigin.NativeLamChainPorts

open NativeLamCopyPorts (lambdaCopy)
open FanNativeWires (route)

variable {f : Frame}

/-- Every port of a surviving node keeps its physical endpoint under the
LAM-copy router. -/
theorem route_retained_port (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) (slot : Nat) :
    route .lam f.positiveId f.negativeId f.before.nextId (.port n slot) =
      some (.port n slot) := by
  simp [route,hp,hn]

/-- The consumed lambda's body is represented by the new body-front principal. -/
theorem route_old_body (f : Frame) :
    route .lam f.positiveId f.negativeId f.before.nextId (.port f.positiveId 2) =
      some (.port (f.before.nextId + 3) 0) := by
  simp [route]

/-- The body entrance of a surviving lambda remains unchanged. -/
theorem route_retained_body (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) :
    route .lam f.positiveId f.negativeId f.before.nextId (.port n 2) =
      some (.port n 2) :=
  route_retained_port hp hn 2

/-- A surviving resident lambda has the same unambiguous old and new labels. -/
theorem retained_lam_labels (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,Tag.lam) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) :
    Readback.label r.net n = some .lam ∧ Readback.label u.net n = some .lam := by
  have fresh : (n,Tag.lam) ∈ u.net.nodes := by
    rw [(NativeLamCopyPorts.after_fire fire act).2.1]
    exact contract_retains_node resident hp hn
  exact ⟨ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) resident,
    ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)) fresh⟩

/-- Any defined route of an old entrance to a retained lambda meets the
same lambda principal after the firing. The entrance itself may be rerouted. -/
theorem retained_lam_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (wire : r.net.HasWire e (.port n 0))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) :
    Readback.mate u.net e' = some (.port n 0) :=
  ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf))
    (NativeLamIdentityPorts.routed_wire fire act wf wire transport (route_retained_port hp hn 0))

/-- The consumed lambda's binder end routes to the new binder-front principal,
from any old entrance whose route is defined. -/
theorem old_binder_mate (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (wire : r.net.HasWire e (.port f.positiveId 1))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e') :
    Readback.mate u.net e' = some (.port (f.before.nextId + 2) 0) := by
  apply ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf))
  apply NativeLamIdentityPorts.routed_wire fire act wf wire transport
  simp [route]

/-- Reading a retained lambda principal exposes the same owner before and
after copying, preserving each side's own stack without relating fan keys. -/
theorem retained_lam_layers [DecidableEq K] [DecidableEq L]
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,Tag.lam) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n 0))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
    (oldKey : Nat → Tag → K) (newKey : Nat → Tag → L)
    (oldCtx : FanContext.Context K) (newCtx : FanContext.Context L) :
    NativeBalancedFanRead.rawMove r.net oldKey e oldCtx = (.abstraction n,oldCtx) ∧
    NativeBalancedFanRead.rawMove u.net newKey e' newCtx = (.abstraction n,newCtx) := by
  obtain ⟨oldLabel,newLabel⟩ := retained_lam_labels fire act wf resident hp hn
  have oldMate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
  have newMate := retained_lam_mate fire act wf wire transport hp hn
  simp [NativeBalancedFanRead.rawMove,oldMate,newMate,oldLabel,newLabel,
    NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify]

end S8S10.PortOrigin.NativeLamChainPorts
