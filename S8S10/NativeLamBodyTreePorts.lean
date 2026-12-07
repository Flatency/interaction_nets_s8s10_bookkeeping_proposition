import S8S10.NativeLamChainPorts

/-! Local executable-reader layers for the retained application and binder
vertices of a body tree during one real LAM-copy firing. -/
namespace S8S10.PortOrigin.NativeLamBodyTreePorts

open NativeLamCopyPorts (lambdaCopy)
open NativeLamChainPorts (route_retained_port)
open FanNativeWires (route)

variable {f : Frame}

private theorem retained_ports (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,tag) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n slot))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) :
    Readback.mate r.net e = some (.port n slot) ∧
    Readback.mate u.net e' = some (.port n slot) ∧
    Readback.label r.net n = some tag ∧ Readback.label u.net n = some tag := by
  have fresh : (n,tag) ∈ u.net.nodes := by
    rw [(NativeLamCopyPorts.after_fire fire act).2.1]
    exact contract_retains_node resident hp hn
  have oldReg := FanNativeWires.Regular.of_wellFormed wf
  have newReg := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  exact ⟨ReadbackSockets.mate_of_wire oldReg wire,
    ReadbackSockets.mate_of_wire newReg
      (NativeLamIdentityPorts.routed_wire fire act wf wire transport
        (route_retained_port hp hn slot)),
    ReadbackSockets.label_of_mem oldReg resident,
    ReadbackSockets.label_of_mem newReg fresh⟩

/-- The function and argument entrances of a surviving native APP retain
both their physical IDs and their physical slot order. -/
theorem app_child_routes (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) :
    route .lam f.positiveId f.negativeId f.before.nextId (.port n 0) = some (.port n 0) ∧
    route .lam f.positiveId f.negativeId f.before.nextId (.port n 1) = some (.port n 1) :=
  ⟨route_retained_port hp hn 0,route_retained_port hp hn 1⟩

/-- A surviving frozen application's function is slot 2 and argument slot 1;
both entrances remain fixed by the LAM-copy router. -/
theorem lapp_child_routes (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) :
    route .lam f.positiveId f.negativeId f.before.nextId (.port n 2) = some (.port n 2) ∧
    route .lam f.positiveId f.negativeId f.before.nextId (.port n 1) = some (.port n 1) :=
  ⟨route_retained_port hp hn 2,route_retained_port hp hn 1⟩

/-- A retained native APP exposes the same function and argument endpoints on
both sides, preserving each side's own fan stack. -/
theorem retained_app_layers [DecidableEq K] [DecidableEq L]
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,Tag.app) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n 2))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
    (oldKey : Nat → Tag → K) (newKey : Nat → Tag → L)
    (oldCtx : FanContext.Context K) (newCtx : FanContext.Context L) :
    NativeBalancedFanRead.rawMove r.net oldKey e oldCtx = (.application (.port n 0) (.port n 1),oldCtx) ∧
    NativeBalancedFanRead.rawMove u.net newKey e' newCtx = (.application (.port n 0) (.port n 1),newCtx) := by
  obtain ⟨oldMate,newMate,oldLabel,newLabel⟩ :=
    retained_ports fire act wf resident wire transport hp hn
  simp [NativeBalancedFanRead.rawMove,oldMate,newMate,oldLabel,newLabel,
    NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify]

/-- A retained frozen application exposes the same ordered child endpoints
on both sides, preserving each side's own fan stack. -/
theorem retained_lapp_layers [DecidableEq K] [DecidableEq L]
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,Tag.lapp) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n 0))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
    (oldKey : Nat → Tag → K) (newKey : Nat → Tag → L)
    (oldCtx : FanContext.Context K) (newCtx : FanContext.Context L) :
    NativeBalancedFanRead.rawMove r.net oldKey e oldCtx = (.application (.port n 2) (.port n 1),oldCtx) ∧
    NativeBalancedFanRead.rawMove u.net newKey e' newCtx = (.application (.port n 2) (.port n 1),newCtx) := by
  obtain ⟨oldMate,newMate,oldLabel,newLabel⟩ :=
    retained_ports fire act wf resident wire transport hp hn
  simp [NativeBalancedFanRead.rawMove,oldMate,newMate,oldLabel,newLabel,
    NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify]

/-- A retained binder reports the same physical lambda owner on both sides.
No de Bruijn lookup or recursive readback equality is assumed here. -/
theorem retained_binder_layers [DecidableEq K] [DecidableEq L]
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,Tag.lam) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n 1))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
    (oldKey : Nat → Tag → K) (newKey : Nat → Tag → L)
    (oldCtx : FanContext.Context K) (newCtx : FanContext.Context L) :
    NativeBalancedFanRead.rawMove r.net oldKey e oldCtx = (.binder n,oldCtx) ∧
    NativeBalancedFanRead.rawMove u.net newKey e' newCtx = (.binder n,newCtx) := by
  obtain ⟨oldMate,newMate,oldLabel,newLabel⟩ :=
    retained_ports fire act wf resident wire transport hp hn
  simp [NativeBalancedFanRead.rawMove,oldMate,newMate,oldLabel,newLabel,
    NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify]

end S8S10.PortOrigin.NativeLamBodyTreePorts
