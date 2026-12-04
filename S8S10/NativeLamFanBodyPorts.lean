import S8S10.NativeLamChainPorts
import S8S10.NativeRetainedFanKeyStability

/-! Actual reader layers at surviving native vertices during LAM-copy.
The public history-derived key is preserved by the real firing, including
an absent key; no independently assigned annotation is substituted. -/
namespace S8S10.PortOrigin.NativeLamFanBodyPorts

open NativeLamCopyPorts (lambdaCopy)
open NativeLamChainPorts (route_retained_port)
open FanNativeWires (route)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove action)
open LampingReadbackConstruction (ForkKey)

/-- A routed entrance sees the same surviving resident and physical slot.
Both labels and both unique mates come from the actual well-formed nets. -/
theorem retained_ports (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,tag) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n slot))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) :
    Readback.mate r.net e = some (.port n slot) ∧
    Readback.mate u.net e' = some (.port n slot) ∧
    Readback.label r.net n = some tag ∧ Readback.label u.net n = some tag := by
  have kept : (n,tag) ∈ u.net.nodes := by
    rw [(NativeLamCopyPorts.after_fire fire act).2.1]
    exact contract_retains_node resident hp hn
  have oldReg := FanNativeWires.Regular.of_wellFormed wf
  have newReg := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  exact ⟨ReadbackSockets.mate_of_wire oldReg wire,
    ReadbackSockets.mate_of_wire newReg
      (NativeLamIdentityPorts.routed_wire fire act wf wire transport
        (route_retained_port hp hn slot)),
    ReadbackSockets.label_of_mem oldReg resident,
    ReadbackSockets.label_of_mem newReg kept⟩

/-- Both executable reader layers perform the same action on the same
incoming context, with the actual old resident key. Equality with the new
resident key is derived from history preservation for this real firing.
This includes every native tag, every reachable slot and the absent-key case. -/
theorem retained_action_layers (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (n,tag) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n slot))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
    (ctx : FanContext.Context (Option ForkKey)) :
    rawMove r.net (labelKey r) e ctx = action (some (tag,labelKey r n tag)) n slot ctx ∧
    rawMove u.net (labelKey u) e' ctx = action (some (tag,labelKey r n tag)) n slot ctx := by
  obtain ⟨oldMate,newMate,oldLabel,newLabel⟩ :=
    retained_ports fire act wf resident wire transport hp hn
  have keys := NativeRetainedFanNames.labelKey_survives fire resident hp hn
  simp only [rawMove,oldMate,newMate,oldLabel,newLabel,Option.map_some,keys,
    and_self]

end S8S10.PortOrigin.NativeLamFanBodyPorts
