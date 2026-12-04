import S8S10.NativeAnnSplice
import S8S10.NativeReadCorridorTransfer

/-! Retained reader layers and their recursive negative entrances for ANN.
These statements concern one executable layer, not recursive read results. -/
namespace S8S10.PortOrigin.NativeAnnRetainedLayer

open ContractPolarity (AtSign)
open NativeBalancedFanRead (action rawMove)
open NativeReadCorridorTransfer (Children)

/-- A negative reading entrance whose endpoint survives the pair removal. -/
def Survivor (g : Net Tag) (bd : List Polarity) (i j : Nat) (e : Endpoint) : Prop :=
  e.away i j ∧ AtSign nativeSignature bd g e .neg

/-- The same survivor remains a negative entrance in the actual contractum. -/
theorem survivor_after (entry : Survivor g bd i j e) :
    Survivor (NativeAnnSplice.after g i j) bd i j e := by
  obtain ⟨away,sign⟩ := entry
  refine ⟨away,?_⟩
  cases e with
  | pin k => exact sign
  | port n s =>
    obtain ⟨tag,resident,slot⟩ := sign
    exact ⟨tag,contract_retains_node resident away.1 away.2,slot⟩

/-- Only the keys of actual retained nodes need to agree. -/
def RetainedKeys (g : Net Tag) (i j : Nat) (oldKey key : Nat → Tag → K) : Prop :=
  ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → oldKey n tag = key n tag

private theorem typed : ValidRHS nativeSignature .dupPos .dupNeg NativeAnnSplice.patch :=
  nativeRhs_valid _ _ true _ NativeAnnSplice.native_patch

/-- Reading a positive port of a retained node recurses only through
negative ports of that same node. This includes every fan-stack branch. -/
theorem action_children [DecidableEq K]
    (resident : (n,tag) ∈ g.nodes) (retained : n ≠ i ∧ n ≠ j)
    (positive : tag.ports[s]? = some .pos) (key : K) (ctx : FanContext.Context K) :
    Children (Survivor g bd i j) (action (some (tag,key)) n s ctx).1 := by
  have neg (k : Nat) (slot : tag.ports[k]? = some .neg) :
      Survivor g bd i j (.port n k) := ⟨retained,tag,resident,slot⟩
  cases tag <;> rcases s with _ | _ | _ | s <;>
    simp [Tag.ports,Tag.principal,Tag.aux] at positive
  all_goals try first
    | exact neg _ rfl
    | exact ⟨neg _ rfl,neg _ rfl⟩
    | trivial
  case dupPos.zero =>
    cases eq : ctx key with
    | nil => simp [action,eq,Children]
    | cons b tail =>
      cases b
      · simpa [action,eq,Children] using neg 1 rfl
      · simpa [action,eq,Children] using neg 2 rfl

/-- A real installed exterior wire gives the same next layer as its old
exit. Boundary-pin mates are covered too: both layers are stuck. -/
theorem wire_move_transport [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (oldExit : Readback.mate g exitPort = some f)
    (newWire : (NativeAnnSplice.after g i j).HasWire e f)
    (outside : f.away i j) (positive : AtSign nativeSignature bd g f .pos)
    (keys : RetainedKeys g i j oldKey key) (ctx : FanContext.Context K) :
    rawMove g oldKey exitPort ctx = rawMove (NativeAnnSplice.after g i j) key e ctx := by
  cases f with
  | pin k =>
    have newMate := ReadbackSockets.mate_of_wire
      (FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live typed)) newWire
    simp [rawMove,oldExit,newMate]
  | port n s =>
    obtain ⟨tag,resident,slot⟩ := positive
    have label := ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) resident
    exact NativeAnnSplice.installed_move wf live oldExit newWire label outside
      (keys n tag resident outside.1 outside.2) ctx

/-- The terminal layer of an open corridor has only surviving negative
recursive entrances. No claim about recursive reads is assumed. -/
theorem retained_children [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (oldExit : Readback.mate g exitPort = some f)
    (outside : f.away i j) (positive : AtSign nativeSignature bd g f .pos)
    (ctx : FanContext.Context K) :
    Children (Survivor g bd i j) (rawMove g key exitPort ctx).1 := by
  cases f with
  | pin k => simp [rawMove,oldExit,Children]
  | port n s =>
    obtain ⟨tag,resident,slot⟩ := positive
    have label := ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) resident
    simpa only [rawMove,oldExit,label,Option.map_some] using
      action_children resident outside slot (key n tag) ctx

/-- An untouched wire retains its exact mate in the ANN contractum. -/
theorem retained_mate
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (oldMate : Readback.mate g e = some f) (he : e.away i j) (hf : f.away i j) :
    Readback.mate (NativeAnnSplice.after g i j) e = some f := by
  apply ReadbackSockets.mate_of_wire
    (FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live typed))
  exact (PassiveReadNormal.mate_wire oldMate).elim
    (fun h => .inl (contract_retains_wire h he hf))
    (fun h => .inr (contract_retains_wire h hf he))

/-- The zero-hop case of the local ANN layer simulation. -/
theorem retained_move [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .dupPos .dupNeg)
    (oldMate : Readback.mate g e = some f) (he : e.away i j) (hf : f.away i j)
    (positive : AtSign nativeSignature bd g f .pos)
    (keys : RetainedKeys g i j oldKey key) (ctx : FanContext.Context K) :
    rawMove g oldKey e ctx = rawMove (NativeAnnSplice.after g i j) key e ctx :=
  wire_move_transport wf live oldMate
    (PassiveReadNormal.mate_wire (retained_mate wf live oldMate he hf)) hf positive keys ctx

end S8S10.PortOrigin.NativeAnnRetainedLayer
