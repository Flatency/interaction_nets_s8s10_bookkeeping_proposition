import S8S10.NativeLamNonfrontPath

/-! A recursive reader visit to the active LAM-copy request must follow its
principal and then expose the consumed lambda owner. These are local facts
about actual moves; no request-avoidance or entry-polarity premise is used. -/
namespace S8S10.PortOrigin.NativeLamRequestGeometry

open NativeBalancedFanRead (rawMove action)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamNonfrontPath (Child)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)

/-- A real reader layer with a recursive child must have inspected an actual
node port. Missing mates and boundary-pin mates produce a stuck layer. -/
theorem raw_child_mate
    (move : rawMove r.net (labelKey r) e ctx = (view,next)) (child : Child view out) :
    ∃ n slot, Readback.mate r.net e = some (.port n slot) := by
  cases mate : Readback.mate r.net e with
  | none =>
    simp only [rawMove,mate] at move
    cases move
    cases child
  | some endpoint =>
    cases endpoint with
    | pin k =>
      simp only [rawMove,mate] at move
      cases move
      cases child
    | port n slot => exact ⟨n,slot,rfl⟩

/-- If a recursive child step inspects the consumed negative request, it
must enter an auxiliary and follow the request principal. Invalid slots
have no recursive child, so no separate polarity premise is needed. -/
theorem request_child (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (mate : Readback.mate r.net e = some (.port f.negativeId slot))
    (move : rawMove r.net (labelKey r) e ctx = (view,next)) (child : Child view out) :
    view = .follow (.port f.negativeId 0) ∧ out = .port f.negativeId 0 := by
  have tag := (NativeLamIdentityPorts.old_labels edge act wf).2
  have step : action (some (.dupNeg,labelKey r f.negativeId .dupNeg))
      f.negativeId slot ctx = (view,next) := by
    simpa only [rawMove,mate,tag,Option.map_some] using move
  rcases slot with _ | _ | _ | slot
  · change (.stuck,ctx) = (view,next) at step
    cases step
    cases child
  · change (.follow (.port f.negativeId 0),push (labelKey r f.negativeId .dupNeg) false ctx) =
      (view,next) at step
    cases step
    cases child
    exact ⟨rfl,rfl⟩
  · change (.follow (.port f.negativeId 0),push (labelKey r f.negativeId .dupNeg) true ctx) =
      (view,next) at step
    cases step
    cases child
    exact ⟨rfl,rfl⟩
  · change (.stuck,ctx) = (view,next) at step
    cases step
    cases child

/-- The actual active principal wire forces the next layer to expose the
old lambda owner and leaves the incoming context unchanged. -/
theorem request_principal (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (ctx : Context (Option ForkKey)) :
    rawMove r.net (labelKey r) (.port f.negativeId 0) ctx = (.abstraction f.positiveId,ctx) := by
  have mate := NativeLamIdentityPorts.old_principal_mate edge act wf
  have tag := (NativeLamIdentityPorts.old_labels edge act wf).1
  simp only [rawMove,mate,tag,Option.map_some,action,NativeOrdinaryComponentRead.classify]

end S8S10.PortOrigin.NativeLamRequestGeometry
