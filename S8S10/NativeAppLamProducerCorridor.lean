import S8S10.NativeAppLamCopyPorts
import S8S10.NativeAppLamCopyKeys
import S8S10.NativeAnnCorridor
import S8S10.NativeLamFanStack
import S8S10.NativeLamFanTrace

/-! A producer-derived pop / APP / fresh LAM / push corridor. Its current
entry wire belongs to the actual final net. No old-entry survival guard or
assumed output stack is required. -/
namespace S8S10.PortOrigin.NativeAppLamProducerCorridor

open NativeAppCopyPorts (appCopy)
open NativeLamCopyPorts (lambdaCopy)
open NativeBalancedFanRead (rawMove setStack)
open NativeRetainedFanNames (labelKey)
open NativeLamIdentityRead (Key)
open NativeLamFanEvents (Event eventAt slotEvent)
open NativeLamFanTrace (Events)
open NativeLamFanWord (Marked Balanced)
open FanContext (Context push)

private theorem slot_eq (b : Bool) : NativeAnnCorridor.slot b = b.toNat + 1 := by
  cases b <;> rfl

/-- The key equality is derived from both actual producer histories. The
last push restores the complete incoming context after the selected pop. -/
theorem restoring_layers (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (contact : fl.negativeId = fa.before.nextId + 2)
    (entry : v.net.HasWire e (.port (fa.before.nextId + 3) 0))
    (ctx : Context Key)
    (top : ctx (labelKey v (fa.before.nextId + 3) .dupPos) = b :: tail) :
    let rest := setStack ctx (labelKey v (fa.before.nextId + 3) .dupPos) tail
    rawMove v.net (labelKey v) e ctx =
      (.follow (.port (fa.before.nextId + 3) (b.toNat+1)),rest) ∧
    rawMove v.net (labelKey v) (.port (fa.before.nextId + 3) (b.toNat+1)) rest =
      (.application (.port (fa.before.nextId + b.toNat) 0)
        (.port (fa.before.nextId + b.toNat) 1),rest) ∧
    rawMove v.net (labelKey v) (.port (fa.before.nextId + b.toNat) 1) rest =
      (.abstraction (fl.before.nextId + b.toNat),rest) ∧
    rawMove v.net (labelKey v) (.port (fl.before.nextId + b.toNat) 2) rest =
      (.follow (.port (fl.before.nextId + 3) 0),ctx) := by
  have wf := reference_compiled_wellFormed closed pre
  have regular := FanNativeWires.Regular.of_wellFormed
    (lamFire.wellFormed (appFire.wellFormed wf))
  have mate := ReadbackSockets.mate_of_wire regular entry
  obtain ⟨_,positive,_,_⟩ := NativeAppLamCopyPorts.branch_labels appFire appAct lamFire lamAct wf b
  have same := NativeAppLamCopyKeys.restoring_pair_of_steps closed pre
    appFire appAct lamFire lamAct contact
  let rest := setStack ctx (labelKey v (fa.before.nextId + 3) .dupPos) tail
  have restore : push (labelKey v (fa.before.nextId + 3) .dupPos) b rest = ctx :=
    NativeLamFanStack.push_setStack_of_cons top
  have pop : rawMove v.net (labelKey v) e ctx =
      (.follow (.port (fa.before.nextId + 3) (b.toNat+1)),rest) := by
    simpa only [rawMove,mate,positive,Option.map_some,slot_eq,
      restore] using
      NativeAnnCorridor.exit (labelKey v (fa.before.nextId + 3) .dupPos) b
        (fa.before.nextId + 3) rest
  obtain ⟨app,lam,fan⟩ := NativeAppLamCopyPorts.branch_layers
    appFire appAct lamFire lamAct wf contact b rest
  rw [same,restore] at fan
  exact ⟨pop,app,lam,fan⟩

/-- The four events come from actual physical inspections and producer
keys. This path introduces fresh lambda b, then restores the input context. -/
theorem restoring_events (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (contact : fl.negativeId = fa.before.nextId + 2)
    (entry : v.net.HasWire e (.port (fa.before.nextId + 3) 0))
    (ctx : Context Key)
    (top : ctx (labelKey v (fa.before.nextId + 3) .dupPos) = b :: tail)
    (env : List Nat) :
    Events v.net (labelKey v) (labelKey v (fa.before.nextId + 3) .dupPos)
      ⟨env,(e,ctx)⟩ [fl.before.nextId + b.toNat] [.pop,.idle,.idle,.push b]
      ⟨(fl.before.nextId + b.toNat)::env,(.port (fl.before.nextId + 3) 0,ctx)⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  have mate := ReadbackSockets.mate_of_wire
    (FanNativeWires.Regular.of_wellFormed (lamFire.wellFormed (appFire.wellFormed wf))) entry
  obtain ⟨appMate,lamMate,fanMate⟩ := NativeAppLamCopyPorts.branch_mates
    appFire appAct lamFire lamAct wf contact b
  obtain ⟨appLabel,posLabel,lamLabel,fanLabel⟩ := NativeAppLamCopyPorts.branch_labels
    appFire appAct lamFire lamAct wf b
  have same := NativeAppLamCopyKeys.restoring_pair_of_steps closed pre
    appFire appAct lamFire lamAct contact
  have popEvent : eventAt v.net (labelKey v)
      (labelKey v (fa.before.nextId + 3) .dupPos) e = .pop := by
    simp [eventAt,mate,posLabel,slotEvent]
  have appEvent : eventAt v.net (labelKey v)
      (labelKey v (fa.before.nextId + 3) .dupPos)
      (.port (fa.before.nextId + 3) (b.toNat+1)) = .idle := by
    simp [eventAt,appMate,appLabel,slotEvent]
  have lamEvent : eventAt v.net (labelKey v)
      (labelKey v (fa.before.nextId + 3) .dupPos)
      (.port (fa.before.nextId + b.toNat) 1) = .idle := by
    simp [eventAt,lamMate,lamLabel,slotEvent]
  have pushEvent : eventAt v.net (labelKey v)
      (labelKey v (fa.before.nextId + 3) .dupPos)
      (.port (fl.before.nextId + b.toNat) 2) = .push b := by
    simp only [eventAt,fanMate,fanLabel,same]
    cases b <;> rfl
  obtain ⟨pop,app,lam,fan⟩ := restoring_layers closed pre
    appFire appAct lamFire lamAct contact entry ctx top
  have path := Events.follow (target := labelKey v (fa.before.nextId + 3) .dupPos)
    (p := ⟨env,(e,ctx)⟩) pop
    (Events.app_arg app (Events.lam (owners := []) lam (Events.follow fan Events.refl)))
  simpa only [NativeRelationalRead.reposition,NativeRelationalRead.under,
    List.nil_append,popEvent,appEvent,lamEvent,pushEvent] using path

/-- The producer corridor carries a structural marker certificate, even
though its first event consumes the exposed marker. -/
theorem restoring_word_marked (b : Bool) : Marked b [.pop,.idle,.idle,.push b] :=
  .restore (Balanced.idle (Balanced.idle Balanced.nil))

end S8S10.PortOrigin.NativeAppLamProducerCorridor
