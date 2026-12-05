import S8S10.NativeKeyedExteriorRead
import S8S10.NativeFanPublicTrace

namespace S8S10.PortOrigin.NativePublicUninspectedRead
open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open NativeKeyedExteriorRead (Uninspected)

/-- Replay the actual public edge after its exact closed compiled prefix.
All retained wires, well-formedness and interpreted key equality follow from
that firing. The premise checks only its old finite, stack-sensitive read.
No Gate, chosen fan bit, front flag, or equality of the retired keys is needed. -/
theorem public_forward (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (edge : Fires R source r f u)
    (uninspected : Uninspected r.net (labelKey r) f.positiveId f.negativeId fuel ctx (.pin 0))
    (old : rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t) :
    rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some t := by
  obtain ⟨o,prior,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  exact NativeKeyedExteriorRead.fire_forward
    (reference_compiled_wellFormed closed prior.steps) fire uninspected old

/-- A successful rooted read tree with neither retiring owner inspected.
The same fuel witnesses both old success and its support predicate. -/
def UninspectedRoot (r : RefState) (f : Frame)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) (t : Term) : Prop :=
  ∃ fuel, rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some t ∧
    Uninspected r.net (labelKey r) f.positiveId f.negativeId fuel ctx (.pin 0)

/-- In particular every public ANN or COMM preserves such an old keyed root.
This is forward preservation, not a converse for failures or new reads. -/
theorem public_root (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (edge : Fires R source r f u) (old : UninspectedRoot r f ctx t) :
    NativeCommReachableRoot.Reads u ctx t := by
  obtain ⟨fuel,hit,safe⟩ := old
  exact ⟨fuel,public_forward closed pre edge safe hit⟩
end S8S10.PortOrigin.NativePublicUninspectedRead
