import S8S10.NativeKeyedExteriorAlignment
import S8S10.NativeKeyedNfrc

namespace S8S10.PortOrigin.NativeKeyedNfrcAlignment
open NativeBalancedFanRead (rawMove rawRead)
open NativeReadCorridorTransfer (Skip)
open NativeKeyedOwnerTransport (Aligned)
open NativeKeyedExteriorAlignment (Preserved)

/-- Equal numbers of actual transparent hops can be removed from a paired
finite observation. This is a cursor relation, not a decoded-value equality. -/
theorem skip_aligned (left : Skip m n p p') (right : Skip m' n q q')
    (pair : Aligned m m' ownerMap (fuel+n) p.2 q.2 p.1 q.1) :
    Aligned m m' ownerMap fuel p'.2 q'.2 p'.1 q'.1 := by
  induction left generalizing q q' with
  | nil => cases right; simpa only [Nat.add_zero] using pair
  | next head tail ih =>
    cases right with
    | next head' tail' =>
      apply ih tail'
      simpa only [Nat.add_assoc,Aligned,head,head'] using pair

/-- The actual NFRC splice changes the incoming route, deleting two
transparent layers. The remaining old finite subtree must avoid the two
consumed nodes; no installed wire or target read is assumed. -/
theorem cancel_preserved (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f s) (rule : f.action = ⟨.nfrcPos,.nfrcNeg,none⟩)
    (valid : NativeAnnRetainedLayer.Survivor r.net bd f.positiveId f.negativeId e)
    (entry : r.net.HasWire e (.port f.negativeId 1))
    (safe : NativeKeyedExteriorRead.Uninspected r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId fuel ctx (.port f.positiveId 1))
    (read : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx
      (.port f.positiveId 1) = some t) :
    Preserved r.net (NativeRetainedFanNames.labelKey r) s.net (NativeRetainedFanNames.labelKey s)
      fuel ctx (.port f.positiveId 1) e := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  have support := NativeKeyedExteriorRead.safe_of_uninspected safe
  cases fire with
  | @fire i j a b rhs live selected =>
    obtain rfl := congrArg Action.positive rule
    obtain rfl := congrArg Action.negative rule
    rw [NativeKeyedNfrc.native_patch] at selected
    cases selected
    apply NativeKeyedExteriorAlignment.contract_preserved wf live
      (nativeRhs_valid _ _ false _ (NativeKeyedNfrc.native_patch false)) keys support read
    intro n slot wire
    obtain ⟨target,out,away,ne⟩ := NativeKeyedNfrc.open_exit wf live valid entry
    have same := Option.some.inj ((ReadbackSockets.mate_of_wire (.of_wellFormed wf) out).symm.trans
      (ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire))
    subst target
    exact NativeKeyedNfrc.splice wf live entry wire valid.1 away ne

/-- Update a paired observation across the real changed corridor. Both
old contexts may carry arbitrary stacks; the owner correspondence stays
unchanged. Fuel decreases by the two removed reader hops, not source cost. -/
theorem cancel_aligned (wf : r.net.WellFormed nativeSignature bd)
    (fire : RefFire o r f s) (rule : f.action = ⟨.nfrcPos,.nfrcNeg,none⟩)
    (valid : NativeAnnRetainedLayer.Survivor r.net bd f.positiveId f.negativeId e)
    (entry : r.net.HasWire e (.port f.negativeId 1))
    (injective : Function.Injective ownerMap)
    (pair : Aligned (rawMove r.net (NativeRetainedFanNames.labelKey r))
      (rawMove r.net (NativeRetainedFanNames.labelKey r)) ownerMap (fuel+2) ctx other e e)
    (left : NativeKeyedExteriorRead.Uninspected r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId fuel ctx (.port f.positiveId 1))
    (right : NativeKeyedExteriorRead.Uninspected r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId fuel other (.port f.positiveId 1))
    (read : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx
      (.port f.positiveId 1) = some t) :
    Aligned (rawMove s.net (NativeRetainedFanNames.labelKey s))
      (rawMove s.net (NativeRetainedFanNames.labelKey s)) ownerMap fuel ctx other e e := by
  have active : ActiveAt nativeSignature r.net f.positiveId f.negativeId .nfrcPos .nfrcNeg := by
    cases fire with
    | @fire i j a b rhs live selected =>
      obtain rfl := congrArg Action.positive rule
      obtain rfl := congrArg Action.negative rule
      exact live
  have paired := skip_aligned
    (NativeKeyedNfrc.skip_two (NativeRetainedFanNames.labelKey r) wf active entry ctx)
    (NativeKeyedNfrc.skip_two (NativeRetainedFanNames.labelKey r) wf active entry other) pair
  exact NativeKeyedExteriorAlignment.aligned_transfer
    (cancel_preserved wf fire rule valid entry left read)
    (cancel_preserved wf fire rule valid entry right (NativeKeyedOwnerTransport.read_transfer injective paired read)) paired

end S8S10.PortOrigin.NativeKeyedNfrcAlignment
