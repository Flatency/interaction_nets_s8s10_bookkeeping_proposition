import S8S10.NativeAnnSplice
import S8S10.NativeAnnEntryGeometry
import S8S10.NativeAnnRetainedLayer
import S8S10.NativeReadCorridorTransfer
import S8S10.NativeRetainedFanKeyStability

/-! One-layer ANN simulation for the executable keyed reader.
The same-key assumption concerns the two old fans, not a pairing selector.
-/
namespace S8S10.PortOrigin.NativeAnnLayerAdapter

open NativeBalancedFanRead (rawMove)
open NativeAnnCorridor (slot)
open NativeReadCorridorTransfer (Skip Layers Children)
open FanContext (Context push)

/-- The two actual fan layers restore the entire incoming key stack. -/
theorem skip_two [DecidableEq K] {oldKey : Nat → Tag → K}
    (entry : Readback.mate g e = some (.port j (slot b)))
    (principal : Readback.mate g (.port j 0) = some (.port i 0))
    (positive : Readback.label g i = some .dupPos)
    (negative : Readback.label g j = some .dupNeg)
    (same : oldKey i .dupPos = oldKey j .dupNeg) (ctx : Context K) :
    Skip (rawMove g oldKey) 2 (e,ctx) (.port i (slot b),ctx) := by
  have one : rawMove g oldKey e ctx =
      (.follow (.port j 0),push (oldKey j .dupNeg) b ctx) := by
    simpa only [rawMove,entry,negative,Option.map_some] using
      NativeAnnCorridor.enter (oldKey j .dupNeg) b j ctx
  have two : rawMove g oldKey (.port j 0) (push (oldKey j .dupNeg) b ctx) =
      (.follow (.port i (slot b)),ctx) := by
    simpa only [rawMove,principal,positive,Option.map_some,same] using
      NativeAnnCorridor.exit (oldKey j .dupNeg) b i ctx
  exact .next (q := (.port j 0,push (oldKey j .dupNeg) b ctx)) one (.next two .nil)

private theorem skip_append (left : Skip m n p q) (right : Skip m k q r) :
    Skip m (n+k) p r := by
  induction left with
  | nil => simpa only [Nat.zero_add] using right
  | next h tail ih => simpa only [Nat.add_right_comm] using Skip.next h (ih right)

/-- A crossed auxiliary link traverses both branches, exactly four hops. -/
theorem skip_four [DecidableEq K] {oldKey : Nat → Tag → K}
    (entry : Readback.mate g e = some (.port j (slot b)))
    (inside : Readback.mate g (.port i (slot b)) = some (.port j (slot !b)))
    (principal : Readback.mate g (.port j 0) = some (.port i 0))
    (positive : Readback.label g i = some .dupPos)
    (negative : Readback.label g j = some .dupNeg)
    (same : oldKey i .dupPos = oldKey j .dupNeg) (ctx : Context K) :
    Skip (rawMove g oldKey) 4 (e,ctx) (.port i (slot !b),ctx) :=
  skip_append (skip_two entry principal positive negative same ctx)
    (skip_two inside principal positive negative same ctx)

open NativeAnnEntryGeometry
open NativeAnnRetainedLayer (Survivor RetainedKeys)

/-- Every surviving negative entrance presents the new executable layer
unchanged, or after exactly two or four transparent old-reader hops.
The complete incoming context is restored, and every recursive child is
again a surviving negative entrance of the old graph. -/
theorem layer_exact [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (same : oldKey i .dupPos = oldKey j .dupNeg)
    (keys : RetainedKeys g i j oldKey key)
    (valid : Survivor g bd i j e) (ctx : Context K) :
    ∃ n p, (n = 0 ∨ n = 2 ∨ n = 4) ∧
      Skip (rawMove g oldKey) n (e,ctx) (p,ctx) ∧
      rawMove g oldKey p ctx = rawMove (NativeAnnSplice.after g i j) key e ctx ∧
      Children (Survivor g bd i j) (rawMove (NativeAnnSplice.after g i j) key e ctx).1 := by
  have regular := FanNativeWires.Regular.of_wellFormed wf
  obtain ⟨f,wire⟩ := wire_exists wf valid.2
  have mate := ReadbackSockets.mate_of_wire regular wire
  have positive := wire_flip wf valid.2 wire
  have notPrincipal : e ≠ .port j 0 := by
    intro eq
    subst e
    exact valid.1.2 rfl
  rcases entry_classification wf live valid.2 notPrincipal wire with kept | ⟨b,rfl⟩
  · have move := NativeAnnRetainedLayer.retained_move wf live mate valid.1 kept positive keys ctx
    have children := NativeAnnRetainedLayer.retained_children (key := oldKey) wf mate kept positive ctx
    rw [move] at children
    exact ⟨0,e,.inl rfl,.nil,move,children⟩
  · have principal := ReadbackSockets.mate_of_wire regular live.2.2.2.2.2.symm
    have posLabel := ReadbackSockets.label_of_mem regular live.2.1
    have negLabel := ReadbackSockets.label_of_mem regular live.2.2.1
    rcases open_route wf live valid.2 valid.1 wire with ⟨f,out,outside,ne⟩ | ⟨inside,f,out,outside,ne⟩
    · have installed := NativeAnnSplice.direct wf live wire out valid.1 outside ne
      have exitMate := ReadbackSockets.mate_of_wire regular out
      have pos := wire_flip wf (positive_aux_negative live b) out
      have move := NativeAnnRetainedLayer.wire_move_transport wf live exitMate installed outside pos keys ctx
      have children := NativeAnnRetainedLayer.retained_children (key := oldKey) wf exitMate outside pos ctx
      rw [move] at children
      exact ⟨2,.port i (slot b),.inr (.inl rfl),
        skip_two mate principal posLabel negLabel same ctx,move,children⟩
    · have installed := NativeAnnSplice.crossed wf live wire inside out valid.1 outside ne
      have exitMate := ReadbackSockets.mate_of_wire regular out
      have pos := wire_flip wf (positive_aux_negative live (!b)) out
      have move := NativeAnnRetainedLayer.wire_move_transport wf live exitMate installed outside pos keys ctx
      have children := NativeAnnRetainedLayer.retained_children (key := oldKey) wf exitMate outside pos ctx
      rw [move] at children
      exact ⟨4,.port i (slot (!b)),.inr (.inr rfl),
        skip_four mate (ReadbackSockets.mate_of_wire regular inside) principal posLabel negLabel same ctx,move,children⟩

/-- The physical ANN geometry supplies the existing whole-reader interface.
No old or new recursive read result is assumed. -/
theorem layers [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (same : oldKey i .dupPos = oldKey j .dupNeg)
    (keys : RetainedKeys g i j oldKey key) :
    Layers (rawMove g oldKey) (rawMove (NativeAnnSplice.after g i j) key)
      (Survivor g bd i j) 4 := by
  intro e ctx valid
  obtain ⟨n,p,count,skip,move,children⟩ := layer_exact wf live same keys valid ctx
  exact ⟨n,(p,ctx),by rcases count with rfl | rfl | rfl <;> decide,skip,move,children⟩

/-- Adapter for an actual ANN event, including its recorded old node IDs.
The oracle's ANN decision and the reader's key equality remain distinct
hypotheses. Survivor-key agreement is needed only at resident old nodes. -/
theorem fire_layers [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : r.net.WellFormed nativeSignature bd) (step : RefFire o r f s)
    (ann : f.action = actionOf .dupPos .dupNeg true)
    (same : oldKey f.positiveId .dupPos = oldKey f.negativeId .dupNeg)
    (keys : RetainedKeys r.net f.positiveId f.negativeId oldKey key) :
    Layers (rawMove r.net oldKey) (rawMove s.net key)
      (Survivor r.net bd f.positiveId f.negativeId) 4 := by
  cases step with
  | @fire i j a b rhs active rule =>
    obtain rfl := congrArg Action.positive ann
    obtain rfl := congrArg Action.negative ann
    have decision : o r i j = true := by
      have pair := congrArg Action.pairing ann
      simpa only [frameOf,actionOf,Bool.and_self,beq_self_eq_true,ite_true,Option.some.injEq] using pair
    change nativeRhs (o r i j) .dupPos .dupNeg = some rhs at rule
    rw [decision,NativeAnnSplice.native_patch] at rule
    cases rule
    exact layers wf active same keys

/-- For every actual ANN with equal contact keys and stable resident keys,
the whole root has the same finite readback semantics, including a
context that already carries pending branches of those keys. -/
theorem fire_root_equiv [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : r.net.WellFormed nativeSignature [.neg]) (step : RefFire o r f s)
    (ann : f.action = actionOf .dupPos .dupNeg true)
    (same : oldKey f.positiveId .dupPos = oldKey f.negativeId .dupNeg)
    (keys : RetainedKeys r.net f.positiveId f.negativeId oldKey key)
    (ctx : Context K) :
    (∃ k, NativeBalancedFanRead.rawRead r.net oldKey k [] ctx (.pin 0) = some t) ↔
    (∃ k, NativeBalancedFanRead.rawRead s.net key k [] ctx (.pin 0) = some t) :=
  NativeReadCorridorTransfer.iff_readable (fire_layers wf step ann same keys)
    (show Survivor r.net [.neg] f.positiveId f.negativeId (.pin 0) from ⟨trivial,rfl⟩)

/-- For the actual retained-key reader, the surviving-key premise is
derived from the firing itself. The only key condition left for ANN
is agreement of the contacting fans before the firing. -/
theorem fire_actual_root_equiv
    (wf : r.net.WellFormed nativeSignature [.neg]) (step : RefFire o r f s)
    (ann : f.action = actionOf .dupPos .dupNeg true)
    (same : NativeRetainedFanNames.labelKey r f.positiveId .dupPos =
      NativeRetainedFanNames.labelKey r f.negativeId .dupNeg)
    (ctx : Context (Option LampingReadbackConstruction.ForkKey)) :
    (∃ k, NativeBalancedFanRead.rawRead r.net (NativeRetainedFanNames.labelKey r)
        k [] ctx (.pin 0) = some t) ↔
    (∃ k, NativeBalancedFanRead.rawRead s.net (NativeRetainedFanNames.labelKey s)
        k [] ctx (.pin 0) = some t) :=
  fire_root_equiv wf step ann same (NativeRetainedFanNames.retained_labelKeys step) ctx

end S8S10.PortOrigin.NativeAnnLayerAdapter
