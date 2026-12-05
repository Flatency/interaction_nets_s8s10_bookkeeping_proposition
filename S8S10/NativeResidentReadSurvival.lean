import S8S10.NativeLamFanBodyPorts

/-! Actual wires and keyed reader layers survive arbitrary native history
extensions which do not consume their two endpoint owners. -/
namespace S8S10.PortOrigin.NativeResidentReadSurvival

open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open FanContext (Context)

/-- Unaffected physical endpoints retain their actual wire under any rule. -/
theorem wire_step (fire : RefFire o r f u) (wire : r.net.HasWire x y)
    (left : x.away f.positiveId f.negativeId)
    (right : y.away f.positiveId f.negativeId) : u.net.HasWire x y := by
  cases fire
  exact wire.elim (fun mem => .inl (contract_retains_wire mem left right))
    (fun mem => .inr (contract_retains_wire mem right left))

/-- The node and its tag are retained by every native rule. -/
theorem resident_step (fire : RefFire o r f u) (live : (n,tag) ∈ r.net.nodes)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId) : (n,tag) ∈ u.net.nodes := by
  cases fire
  exact contract_retains_node live hp hn

/-- An arbitrary finite delay cannot alter a wire whose endpoints survive. -/
theorem wire_trace (path : Schedule.Trace (RefFire o) fs r u) (wire : r.net.HasWire x y)
    (away : ∀ f ∈ fs, x.away f.positiveId f.negativeId ∧ y.away f.positiveId f.negativeId) :
    u.net.HasWire x y := by
  induction path with
  | nil => exact wire
  | @cons r f mid fs u fire _ ih =>
    exact ih (wire_step fire wire (away f (.head _)).1 (away f (.head _)).2)
      (fun e member => away e (.tail _ member))

/-- Actual mate, actual label and actual retained key all persist. Thus the
complete reader layer is equal for every incoming context, with no assumed
post-history key equality and no successful-read premise. -/
theorem layer_step (fire : RefFire o r f u)
    (wf : r.net.WellFormed nativeSignature bd) (live : (n,tag) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n slot))
    (away : e.away f.positiveId f.negativeId)
    (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
    (ctx : Context (Option LampingReadbackConstruction.ForkKey)) :
    rawMove u.net (labelKey u) e ctx = rawMove r.net (labelKey r) e ctx := by
  have oldReg := FanNativeWires.Regular.of_wellFormed wf
  have newReg := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have oldMate := ReadbackSockets.mate_of_wire oldReg wire
  have newMate := ReadbackSockets.mate_of_wire newReg (wire_step fire wire away ⟨hp,hn⟩)
  have oldLabel := ReadbackSockets.label_of_mem oldReg live
  have newLabel := ReadbackSockets.label_of_mem newReg (resident_step fire live hp hn)
  simp only [rawMove,oldMate,newMate,oldLabel,newLabel,Option.map_some,
    NativeRetainedFanNames.labelKey_survives fire live hp hn]

/-- The same real layer survives a finite sequence of arbitrary native rules
outside its physical support. This includes preservation of its producer key. -/
theorem layer_trace (path : Schedule.Trace (RefFire o) fs r u)
    (wf : r.net.WellFormed nativeSignature bd) (live : (n,tag) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n slot))
    (away : ∀ f ∈ fs, e.away f.positiveId f.negativeId ∧ n ≠ f.positiveId ∧ n ≠ f.negativeId)
    (ctx : Context (Option LampingReadbackConstruction.ForkKey)) :
    rawMove u.net (labelKey u) e ctx = rawMove r.net (labelKey r) e ctx := by
  induction path with
  | nil => rfl
  | @cons r f mid fs u fire _ ih =>
    obtain ⟨endAway,hp,hn⟩ := away f (.head _)
    have next := ih (fire.wellFormed wf) (resident_step fire live hp hn)
      (wire_step fire wire endAway ⟨hp,hn⟩) (fun e mem => away e (.tail _ mem))
    exact next.trans (layer_step fire wf live wire endAway hp hn ctx)

end S8S10.PortOrigin.NativeResidentReadSurvival
