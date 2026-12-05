import S8S10.NativeAnnLayerAdapter

/-! Actual unary NFRC cancellation for the finite keyed reader, with no
ordinary-read premise and no condition on the incoming key stacks. -/
namespace S8S10.PortOrigin.NativeKeyedNfrc
open ContractPolarity (AtSign)
open NativeAnnEntryGeometry (wire_exists wire_flip sign_unique)
open NativeAnnRetainedLayer (Survivor RetainedKeys retained_children)
open NativeBalancedFanRead (rawMove rawRead)
open NativeReadCorridorTransfer (Skip Layers Children)
open ContractWire ContractWire.Connectivity ContractWirePath

def patch : Net Tag := ⟨[],[(.pin 0,.pin 1)]⟩
theorem native_patch (b : Bool) : nativeRhs b .nfrcPos .nfrcNeg = some patch := rfl
private theorem typed : ValidRHS nativeSignature .nfrcPos .nfrcNeg patch :=
  nativeRhs_valid _ _ false _ (native_patch false)
abbrev after (g : Net Tag) (i j : Nat) := contract nativeSignature g i j .nfrcPos .nfrcNeg patch

private theorem outer (h : e.away i j) : oldEnd i j 1 e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port n k => obtain ⟨hi,hj⟩ := h; simp [oldEnd,hi,hj]

private theorem stage_wire (w : g.HasWire e f) (he : oldEnd i j 1 e = some u)
    (hf : oldEnd i j 1 f = some v) :
    Walk (staged nativeSignature g i j .nfrcPos patch) u v := by
  have insert {x y a b} (mem : (x,y) ∈ g.wires)
      (hx : oldEnd i j 1 x = some a) (hy : oldEnd i j 1 y = some b) :
      Walk (staged nativeSignature g i j .nfrcPos patch) a b :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(x,y),mem,by
      change both (oldEnd i j 1) (x,y) = some (a,b)
      simp [both,hx,hy]⟩))
  exact w.elim (fun m => insert m he hf) (fun m => (insert m hf he).symm)

/-- The actual arity-one patch joins the two exterior ends. -/
theorem splice (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .nfrcPos .nfrcNeg)
    (entry : g.HasWire e (.port j 1)) (out : g.HasWire (.port i 1) f)
    (he : e.away i j) (hf : f.away i j) (ne : e ≠ f) :
    (after g i j).HasWire e f := by
  have neg : oldEnd i j 1 (.port j 1) = some (.socket 1) := by simp [oldEnd,Ne.symm live.1]
  have pos : oldEnd i j 1 (.port i 1) = some (.socket 0) := by simp [oldEnd]
  have seam : Walk (staged nativeSignature g i j .nfrcPos patch) (.socket 1) (.socket 0) :=
    Walk.symm (.edge (List.mem_append_right _ (.head _)))
  exact (hasWire_iff wf live typed e f).mpr
    ⟨ne,(stage_wire entry (outer he) neg).trans (seam.trans (stage_wire out pos (outer hf)))⟩

/-- Polarity and principal pairing leave just one possible consumed head. -/
theorem entry_cases (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .nfrcPos .nfrcNeg)
    (valid : Survivor g bd i j e) (wire : g.HasWire e f) :
    f.away i j ∨ f = .port j 1 := by
  have positive := wire_flip wf valid.2 wire
  cases f with
  | pin => exact .inl trivial
  | port n slot =>
    obtain ⟨tag,node,decl⟩ := positive
    have reg := FanNativeWires.Regular.of_wellFormed wf
    by_cases ni : n = i
    · subst n
      obtain rfl := reg.tag_eq node live.2.1
      have zero : slot = 0 := by
        cases slot with
        | zero => rfl
        | succ slot => cases slot <;> simp [nativeSignature,Tag.aux,Polarity.flip] at decl
      subst slot
      have eq := unique_mate reg.unique wire.symm live.2.2.2.2.2
      subst e
      exact (valid.1.2 rfl).elim
    · by_cases nj : n = j
      · subst n
        obtain rfl := reg.tag_eq node live.2.2.1
        have one : slot = 1 := by
          cases slot with
          | zero => contradiction
          | succ slot => cases slot with
            | zero => rfl
            | succ slot => simp [nativeSignature,Tag.aux,Polarity.flip] at decl
        exact .inr (one ▸ rfl)
      · exact .inl ⟨ni,nj⟩

/-- Entering from outside rules out the closed auxiliary component. -/
theorem open_exit (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .nfrcPos .nfrcNeg)
    (valid : Survivor g bd i j e) (entry : g.HasWire e (.port j 1)) :
    ∃ f, g.HasWire (.port i 1) f ∧ f.away i j ∧ e ≠ f := by
  have neg : AtSign nativeSignature bd g (.port i 1) .neg := ⟨_,live.2.1,rfl⟩
  obtain ⟨f,out⟩ := wire_exists wf neg
  have positive := wire_flip wf neg out
  have away : f.away i j := by
    cases f with
    | pin => trivial
    | port n slot =>
      obtain ⟨tag,node,decl⟩ := positive
      have reg := FanNativeWires.Regular.of_wellFormed wf
      constructor
      · intro eq
        subst n
        obtain rfl := reg.tag_eq node live.2.1
        have zero : slot = 0 := by
          cases slot with
          | zero => rfl
          | succ slot => cases slot <;> simp [nativeSignature,Tag.aux,Polarity.flip] at decl
        subst slot
        have eq := unique_mate reg.unique out.symm live.2.2.2.2.2
        exact live.1 (Endpoint.port.inj eq).1
      · intro eq
        subst n
        obtain rfl := reg.tag_eq node live.2.2.1
        have one : slot = 1 := by
          cases slot with
          | zero => contradiction
          | succ slot => cases slot with
            | zero => rfl
            | succ slot => simp [nativeSignature,Tag.aux,Polarity.flip] at decl
        subst slot
        have eq := unique_mate reg.unique entry.symm out.symm
        subst e
        exact valid.1.1 rfl
  refine ⟨f,out,away,?_⟩
  intro eq
  subst f
  cases sign_unique wf valid.2 positive

/-- NFRC layers leave the entire incoming context unchanged. -/
theorem skip_two [DecidableEq K] (key : Nat → Tag → K)
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .nfrcPos .nfrcNeg)
    (entry : g.HasWire e (.port j 1)) (ctx : FanContext.Context K) :
    Skip (rawMove g key) 2 (e,ctx) (.port i 1,ctx) := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have one : rawMove g key e ctx = (.follow (.port j 0),ctx) := by
    simp only [rawMove,ReadbackSockets.mate_of_wire reg entry,
      ReadbackSockets.label_of_mem reg live.2.2.1,Option.map_some]
    rfl
  have two : rawMove g key (.port j 0) ctx = (.follow (.port i 1),ctx) := by
    simp only [rawMove,ReadbackSockets.mate_of_wire reg live.2.2.2.2.2.symm,
      ReadbackSockets.label_of_mem reg live.2.1,Option.map_some]
    rfl
  exact .next (q := (.port j 0,ctx)) one (.next two .nil)

private theorem move_transport [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .nfrcPos .nfrcNeg)
    (old : Readback.mate g p = some f) (installed : (after g i j).HasWire e f)
    (away : f.away i j) (keys : RetainedKeys g i j oldKey key) :
    rawMove g oldKey p ctx = rawMove (after g i j) key e ctx := by
  have reg := FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live typed)
  have mate := ReadbackSockets.mate_of_wire reg installed
  cases f with
  | pin => simp [rawMove,old,mate]
  | port n slot =>
    cases label : Readback.label g n with
    | none =>
      have declared := (FanNativeWires.Regular.of_wellFormed wf).declared
        (FanNativeWires.end_of_wire (PassiveReadNormal.mate_wire old).symm)
      obtain ⟨tag,node,_⟩ := declared
      have found := ReadbackSockets.label_of_mem (.of_wellFormed wf) node
      rw [label] at found
      contradiction
    | some tag =>
      have node := PassiveReadNormal.label_live label
      have found := ReadbackSockets.label_of_mem reg (contract_retains_node node away.1 away.2)
      simp only [rawMove,old,mate,label,found,Option.map_some,keys n tag node away.1 away.2]

/-- Actual physical geometry supplies zero or two old hops for each new
layer; all recursive children remain negative surviving old entrances. -/
theorem layers [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .nfrcPos .nfrcNeg)
    (keys : RetainedKeys g i j oldKey key) :
    Layers (rawMove g oldKey) (rawMove (after g i j) key) (Survivor g bd i j) 2 := by
  intro e ctx valid
  have reg := FanNativeWires.Regular.of_wellFormed wf
  obtain ⟨f,wire⟩ := wire_exists wf valid.2
  have mate := ReadbackSockets.mate_of_wire reg wire
  have positive := wire_flip wf valid.2 wire
  rcases entry_cases wf live valid wire with away | rfl
  · have installed : (after g i j).HasWire e f := wire.elim
      (fun h => .inl (contract_retains_wire h valid.1 away))
      (fun h => .inr (contract_retains_wire h away valid.1))
    have move := move_transport (ctx := ctx) wf live mate installed away keys
    have children := retained_children (key := oldKey) wf mate away positive ctx
    rw [move] at children
    exact ⟨0,(e,ctx),by decide,.nil,move,children⟩
  · obtain ⟨f,out,away,ne⟩ := open_exit wf live valid wire
    have installed := splice wf live wire out valid.1 away ne
    have exitMate := ReadbackSockets.mate_of_wire reg out
    have positive := wire_flip wf (show AtSign nativeSignature bd g (.port i 1) .neg from ⟨_,live.2.1,rfl⟩) out
    have move := move_transport (ctx := ctx) wf live exitMate installed away keys
    have children := retained_children (key := oldKey) wf exitMate away positive ctx
    rw [move] at children
    exact ⟨2,(.port i 1,ctx),by decide,skip_two oldKey wf live wire ctx,move,children⟩

/-- Real RefFire adapter, with actual stable producer keys. -/
theorem fire_layers (wf : r.net.WellFormed nativeSignature bd) (step : RefFire o r f s)
    (cancel : f.action = ⟨.nfrcPos,.nfrcNeg,none⟩) :
    Layers (rawMove r.net (NativeRetainedFanNames.labelKey r))
      (rawMove s.net (NativeRetainedFanNames.labelKey s))
      (Survivor r.net bd f.positiveId f.negativeId) 2 := by
  have keys := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire i j a b rhs active rule =>
    obtain rfl := congrArg Action.positive cancel
    obtain rfl := congrArg Action.negative cancel
    rw [native_patch] at rule
    cases rule
    exact layers wf active keys

/-- Same-fuel whole-root forward preservation, independent of ordinary
readability, and for every incoming stack and lexical environment. -/
theorem fire_forward (wf : r.net.WellFormed nativeSignature [.neg]) (step : RefFire o r f s)
    (cancel : f.action = ⟨.nfrcPos,.nfrcNeg,none⟩)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx (.pin 0) = some t) :
    rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx (.pin 0) = some t :=
  NativeReadCorridorTransfer.forward (fire_layers wf step cancel) ⟨trivial,rfl⟩ old

/-- The reverse expansion uses at most three old layers per new layer.
This is reader fuel, not a machine-runtime cost claim. -/
theorem fire_root_equiv (wf : r.net.WellFormed nativeSignature [.neg]) (step : RefFire o r f s)
    (cancel : f.action = ⟨.nfrcPos,.nfrcNeg,none⟩) :
    (∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx (.pin 0) = some t) :=
  NativeReadCorridorTransfer.iff_readable (fire_layers wf step cancel) ⟨trivial,rfl⟩

end S8S10.PortOrigin.NativeKeyedNfrc
