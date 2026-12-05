import S8S10.NativeAnnCorridor
import S8S10.NativeLamFanStack
import S8S10.NativeLamFanBodyPorts
import S8S10.NativeReadCorridorTransfer

/-! Two real same-key fan passages in a fixed well-formed native net.
Both orders restore the full context when their physical branch agrees.
These local results neither prescribe an ANN decision nor assume a read result. -/
namespace S8S10.PortOrigin.NativeLamFanRoundTrip

open NativeBalancedFanRead (rawMove setStack)
open NativeRetainedFanNames (labelKey)
open NativeReadCorridorTransfer (Skip)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)

abbrev Key := Option ForkKey
abbrev move (r : RefState) := rawMove r.net (labelKey r)

variable {r : RefState} {c d : Bool} {target : Key}

private theorem slot_eq (b : Bool) : NativeAnnCorridor.slot b = b.toNat + 1 := by
  cases b <;> rfl

private theorem negative (wf : r.net.WellFormed nativeSignature bd)
    (live : (n,Tag.dupNeg) ∈ r.net.nodes) (name : labelKey r n .dupNeg = target)
    (wire : r.net.HasWire e (.port n (c.toNat+1))) (ctx : Context Key) :
    move r e ctx = (.follow (.port n 0),push target c ctx) := by
  have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
  have label := ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) live
  simpa only [move,rawMove,mate,label,Option.map_some,name,slot_eq] using
    NativeAnnCorridor.enter target c n ctx

private theorem positive_push (wf : r.net.WellFormed nativeSignature bd)
    (live : (m,Tag.dupPos) ∈ r.net.nodes) (name : labelKey r m .dupPos = target)
    (wire : r.net.HasWire e (.port m 0)) (c : Bool) (ctx : Context Key) :
    move r e (push target c ctx) = (.follow (.port m (c.toNat+1)),ctx) := by
  have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
  have label := ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) live
  simpa only [move,rawMove,mate,label,Option.map_some,name,slot_eq] using
    NativeAnnCorridor.exit target c m ctx

private theorem positive_pop (wf : r.net.WellFormed nativeSignature bd)
    (live : (m,Tag.dupPos) ∈ r.net.nodes) (name : labelKey r m .dupPos = target)
    (wire : r.net.HasWire e (.port m 0)) (top : ctx target = c :: tail) :
    move r e ctx = (.follow (.port m (c.toNat+1)),setStack ctx target tail) := by
  have restore := NativeLamFanStack.push_setStack_of_cons top
  simpa only [restore] using positive_push wf live name wire c (setStack ctx target tail)

/-- Entering negative branch c then its actual same-key positive principal
consumes precisely the just-pushed bit and restores every key's stack. -/
theorem push_pop_layers (wf : r.net.WellFormed nativeSignature bd)
    (negLive : (n,Tag.dupNeg) ∈ r.net.nodes) (posLive : (m,Tag.dupPos) ∈ r.net.nodes)
    (negKey : labelKey r n .dupNeg = target) (posKey : labelKey r m .dupPos = target)
    (entry : r.net.HasWire e (.port n (c.toNat+1)))
    (principal : r.net.HasWire (.port n 0) (.port m 0)) (ctx : Context Key) :
    move r e ctx = (.follow (.port n 0),push target c ctx) ∧
    move r (.port n 0) (push target c ctx) = (.follow (.port m (c.toNat+1)),ctx) :=
  ⟨negative wf negLive negKey entry ctx,positive_push wf posLive posKey principal c ctx⟩

theorem push_pop_skip (wf : r.net.WellFormed nativeSignature bd)
    (negLive : (n,Tag.dupNeg) ∈ r.net.nodes) (posLive : (m,Tag.dupPos) ∈ r.net.nodes)
    (negKey : labelKey r n .dupNeg = target) (posKey : labelKey r m .dupPos = target)
    (entry : r.net.HasWire e (.port n (c.toNat+1)))
    (principal : r.net.HasWire (.port n 0) (.port m 0)) (ctx : Context Key) :
    Skip (move r) 2 (e,ctx) (.port m (c.toNat+1),ctx) := by
  obtain ⟨first,second⟩ := push_pop_layers wf negLive posLive negKey posKey entry principal ctx
  exact .next (q := (.port n 0,push target c ctx)) first (.next second .nil)

/-- A positive principal selects its actual current head c. If that exit is
wired to negative auxiliary d, the second step replaces c by d. Neither
branch is identified with an external copy-frame bit. -/
theorem pop_push_replace_layers (wf : r.net.WellFormed nativeSignature bd)
    (posLive : (m,Tag.dupPos) ∈ r.net.nodes) (negLive : (n,Tag.dupNeg) ∈ r.net.nodes)
    (posKey : labelKey r m .dupPos = target) (negKey : labelKey r n .dupNeg = target)
    (entry : r.net.HasWire e (.port m 0))
    (between : r.net.HasWire (.port m (c.toNat+1)) (.port n (d.toNat+1)))
    (top : ctx target = c :: tail) :
    move r e ctx = (.follow (.port m (c.toNat+1)),setStack ctx target tail) ∧
    move r (.port m (c.toNat+1)) (setStack ctx target tail) =
      (.follow (.port n 0),push target d (setStack ctx target tail)) :=
  ⟨positive_pop wf posLive posKey entry top,
    negative wf negLive negKey between (setStack ctx target tail)⟩

/-- Re-entering the same physical branch after a positive pop restores the
entire original context, with no independently supplied context equality. -/
theorem pop_push_layers (wf : r.net.WellFormed nativeSignature bd)
    (posLive : (m,Tag.dupPos) ∈ r.net.nodes) (negLive : (n,Tag.dupNeg) ∈ r.net.nodes)
    (posKey : labelKey r m .dupPos = target) (negKey : labelKey r n .dupNeg = target)
    (entry : r.net.HasWire e (.port m 0))
    (between : r.net.HasWire (.port m (c.toNat+1)) (.port n (c.toNat+1)))
    (top : ctx target = c :: tail) :
    move r e ctx = (.follow (.port m (c.toNat+1)),setStack ctx target tail) ∧
    move r (.port m (c.toNat+1)) (setStack ctx target tail) = (.follow (.port n 0),ctx) := by
  simpa only [NativeLamFanStack.push_setStack_of_cons top] using
    pop_push_replace_layers wf posLive negLive posKey negKey entry between top

theorem pop_push_skip (wf : r.net.WellFormed nativeSignature bd)
    (posLive : (m,Tag.dupPos) ∈ r.net.nodes) (negLive : (n,Tag.dupNeg) ∈ r.net.nodes)
    (posKey : labelKey r m .dupPos = target) (negKey : labelKey r n .dupNeg = target)
    (entry : r.net.HasWire e (.port m 0))
    (between : r.net.HasWire (.port m (c.toNat+1)) (.port n (c.toNat+1)))
    (top : ctx target = c :: tail) :
    Skip (move r) 2 (e,ctx) (.port n 0,ctx) := by
  obtain ⟨first,second⟩ := pop_push_layers wf posLive negLive posKey negKey entry between top
  exact .next (q := (.port m (c.toNat+1),setStack ctx target tail)) first (.next second .nil)

/-- A genuinely crossed re-entry changes the exposed bit. This is a local
consequence of the stated actual wire, not a claim of compiled reachability. -/
theorem pop_push_mismatch (wf : r.net.WellFormed nativeSignature bd)
    (posLive : (m,Tag.dupPos) ∈ r.net.nodes) (negLive : (n,Tag.dupNeg) ∈ r.net.nodes)
    (posKey : labelKey r m .dupPos = target) (negKey : labelKey r n .dupNeg = target)
    (entry : r.net.HasWire e (.port m 0))
    (between : r.net.HasWire (.port m (c.toNat+1)) (.port n (d.toNat+1)))
    (top : ctx target = c :: tail) (different : c ≠ d) :
    Skip (move r) 2 (e,ctx) (.port n 0,push target d (setStack ctx target tail)) ∧
    push target d (setStack ctx target tail) target = d :: tail ∧
    push target d (setStack ctx target tail) ≠ ctx := by
  obtain ⟨first,second⟩ := pop_push_replace_layers wf posLive negLive posKey negKey entry between top
  have head : push target d (setStack ctx target tail) target = d :: tail := by simp [push,setStack]
  refine ⟨.next (q := (.port m (c.toNat+1),setStack ctx target tail)) first (.next second .nil),head,?_⟩
  intro same
  have bits : d = c := (List.cons.inj (head.symm.trans ((congrFun same target).trans top))).1
  exact different bits.symm

end S8S10.PortOrigin.NativeLamFanRoundTrip
