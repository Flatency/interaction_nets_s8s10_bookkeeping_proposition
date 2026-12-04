import S8S10.FrozenHeadSchedule
import S8S10.GroupedInitialFanDomain

namespace S8S10.PortOrigin.FrozenHeadBindings

open Lamping
open FrozenHeadBeta
open LampingProjection (encode)
open LampingTerminalPaths (Covers)
open LineageRootObservation (Cursor)

/-- The Lamping witness exposes the very first source redex, has a
    singleton beta fibre, and reads the capture-avoiding contractum. -/
theorem source_graph (ct : (source b x).Closed) :
    ∃ g schemas, LampingProjection.FirstExposure (encode (source b x)) [] g schemas ∧
      AG.GraphTrace (AG.ActualNet.initial (encode (source b x))) g schemas ∧
      AG.Matches g.net (.inl ()) (encode (b.instantiate x)) := by
  have beta : Lambda.BetaAt (encode (source b x)) [] (encode (b.instantiate x)) :=
    ⟨_,_,rfl,congrArg some (LampingProjection.contract b x).symm⟩
  rw [← FiniteSourceHistory.initial_erase (source b x)] at beta
  obtain ⟨s,cut,end_⟩ := LampingProjection.step_of_beta_at beta
  obtain ⟨g,schemas,fiber,trace,matching⟩ := LampingProjection.realize_first ct cut
  exact ⟨g,schemas,fiber,trace,end_ ▸ matching⟩

/-- The result wire still terminates at the return of a live NFRC−.
    The two forced steps have allocated no positive fan. -/
theorem residual (ct : (source b x).Closed) :
    let g := (afterBeta b x).net
    let d := base b x + 1
    g.HasWire (.pin 0) (.port d 1) ∧ (d,.nfrcNeg) ∈ g.nodes ∧ ∀ i, (i,.dupPos) ∉ g.nodes := by
  let g := (initial b x).net
  have wf : g.WellFormed nativeSignature [.neg] := compileRoot_wellFormed _ _ ct
  have gt : 2 < base b x := Nat.lt_of_le_of_ne (by
    have h := g.lt_nextId_of_mem (rotation_active b x).2.1
    change 1 < base b x at h; omega) (beta_active ct).1
  have pin := FrozenHeadSchedule.rotation_wire (n := 1) (slot := 1) wf (rotation_active b x)
    (.inl (FrozenHeadSchedule.initial_pin b x)) rfl (k := 2) rfl (by decide) (by simp)
  have keep : (Endpoint.port (base b x+1) 1).away 2 (base b x) := ⟨by omega,by omega⟩
  refine ⟨pin.elim (fun m => Or.inl (contract_retains_wire m trivial keep)) (fun m => Or.inr (contract_retains_wire m keep trivial)),?_,?_⟩
  · apply contract_retains_node _ keep.1 keep.2
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(1,.nfrcNeg),by decide,rfl⟩)
  · intro i node
    rcases FanExchangeGraph.contract_member.mp node with ⟨prior,_,_⟩ | ⟨_,impossible,_⟩
    · rcases FanExchangeGraph.contract_member.mp prior with ⟨seed,_,_⟩ | ⟨k,fresh,_⟩
      · exact GroupedInitialFanDomain.compile_no_dupPos _ _ i seed
      · change (k,Tag.dupPos) ∈ [(0,.app),(1,.nfrcNeg)] at fresh
        simp at fresh
    · cases impossible

/-- Begin on the principal of the surviving root demand. The observer
    reaches this port by following the external pin to its return. -/
def cursor (K : Type) (b x : Term) : Cursor K := ⟨[],fun _ => [],.port (base b x+1) 0⟩

private theorem input_at_demand {g : Net Tag} (reg : FanNativeWires.Regular g)
    (wire : g.HasWire (.pin 0) (.port d 1)) (tag : (d,.nfrcNeg) ∈ g.nodes) :
    Readback.graphInput? (graphOf g) =
      Readback.readAt g (Readback.fuelBound g) [] (.port d 0) := by
  change Readback.readInput g _ = _
  simp [Readback.readInput,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg tag,guard]

/-- A checkable correspondence for arbitrary bodies, including copying
    and erasing ones. Each native path is queried on the real residual.
    The fuel in graphInput? is supplied by the native graph. -/
theorem paths_iff {K : Type} [DecidableEq K] (ct : (source b x).Closed) (keys : Nat → Option K)
    (available : ∀ i, (i,.dupNeg) ∈ (afterBeta b x).net.nodes → keys i ≠ none)
    {g : AG.ActualNet (AG.Boundary (encode (source b x)))}
    (matching : AG.Matches g.net (.inl ()) (encode (b.instantiate x))) :
    Covers (afterBeta b x).net keys (cursor K b x) g (.inl ()) ↔
      Readback.graphInput? (graphOf (afterBeta b x).net) = some (b.instantiate x) := by
  obtain ⟨root,tag,nopos⟩ := residual ct
  have wf := reference_compiled_wellFormed ct (FrozenHeadBeta.trace (fun _ _ _ => false) ct).1.steps
  have reg := FanNativeWires.Regular.of_wellFormed wf
  rw [LampingTerminalPaths.covers_iff_read matching,input_at_demand reg root tag]
  constructor
  · rintro ⟨k,read⟩
    rw [FanFreeReadback.finite_read keys nopos available] at read
    exact Readback.readAt_bound read
  · intro read
    refine ⟨Readback.fuelBound (afterBeta b x).net,?_⟩
    rw [FanFreeReadback.finite_read keys nopos available]
    exact read

end S8S10.PortOrigin.FrozenHeadBindings
