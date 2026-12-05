import S8S10.NativeLamFanTrace
import S8S10.NativeLamCopyKeys
import S8S10.NativeLamRequestGeometry
import S8S10.NativeLamIdentityPorts

/-! Replacing a negative frontier by a real lambda copy exchanges the order
of one marker push and one lambda layer. Actual installation keeps the same
branch, actual producer history keeps the same key, and the body cursor is
routed to the new body's negative-front principal. -/
namespace S8S10.PortOrigin.NativeLamFrontierChunk

open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamFanEvents (eventAt slotEvent)
open NativeLamFanTrace (Events)
open NativeRelationalRead (Point)
open FanContext (Context push)

abbrev Key := Option LampingReadbackConstruction.ForkKey

/-- The two local paths have the same pushed context. Their lexical owner
and body cursor are explicitly different, as required by real LAM copying.
The exterior-entry guard is purely about the old endpoint, not its stack. -/
theorem chunks (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (b : Bool) (entry : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (away : e.away f.positiveId f.negativeId) (env : List Nat) (ctx : Context Key) :
    Events r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      ⟨env,(e,ctx)⟩ [f.positiveId] [.push b,.idle]
      ⟨f.positiveId::env,(.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b ctx)⟩ ∧
    Events u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      ⟨env,(e,ctx)⟩ [f.before.nextId+b.toNat] [.idle,.push b]
      ⟨(f.before.nextId+b.toNat)::env,
        (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b ctx)⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  obtain ⟨oldLamLabel,oldNegLabel⟩ := NativeLamIdentityPorts.old_labels fire act wf
  have oldEntry := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) entry
  have oldPrincipal := NativeLamIdentityPorts.old_principal_mate fire act wf
  have oldPush : rawMove r.net (labelKey r) e ctx =
      (.follow (.port f.negativeId 0),push (labelKey r f.negativeId .dupNeg) b ctx) := by
    cases b <;> simp only [rawMove,oldEntry,oldNegLabel,Option.map_some] <;> rfl
  have oldLam := NativeLamRequestGeometry.request_principal fire act wf
    (push (labelKey r f.negativeId .dupNeg) b ctx)
  have oldPushEvent : eventAt r.net (labelKey r) (labelKey r f.negativeId .dupNeg) e = .push b := by
    cases b <;> simp only [eventAt,oldEntry,oldNegLabel,ite_true] <;> rfl
  have oldLamEvent : eventAt r.net (labelKey r) (labelKey r f.negativeId .dupNeg)
      (.port f.negativeId 0) = .idle := by
    simp [eventAt,oldPrincipal,oldLamLabel,slotEvent]
  have newEntry := NativeLamIdentityPorts.branch_entry_mate fire act wf b entry away
  obtain ⟨newLamLabel,_,newNegLabel⟩ := NativeLamCopyPorts.installed_labels fire act wf b
  have bodyMate := NativeLamCopyPorts.body_mate fire act wf b
  have bodyKey := (NativeLamCopyKeys.front_keys_of_steps closed pre fire act).2
  have newLam : rawMove u.net (labelKey u) e ctx = (.abstraction (f.before.nextId+b.toNat),ctx) := by
    simp only [rawMove,newEntry,newLamLabel,Option.map_some]
    rfl
  have newPush : rawMove u.net (labelKey u) (.port (f.before.nextId+b.toNat) 2) ctx =
      (.follow (.port (f.before.nextId+3) 0),push (labelKey r f.negativeId .dupNeg) b ctx) := by
    cases b <;> simp only [rawMove,bodyMate,newNegLabel,Option.map_some,bodyKey] <;> rfl
  have newLamEvent : eventAt u.net (labelKey u) (labelKey r f.negativeId .dupNeg) e = .idle := by
    simp [eventAt,newEntry,newLamLabel,slotEvent]
  have newPushEvent : eventAt u.net (labelKey u) (labelKey r f.negativeId .dupNeg)
      (.port (f.before.nextId+b.toNat) 2) = .push b := by
    cases b <;> simp only [eventAt,bodyMate,newNegLabel,bodyKey,ite_true] <;> rfl
  constructor
  · have lamPath := Events.lam (target := labelKey r f.negativeId .dupNeg)
      (p := (⟨env,(.port f.negativeId 0,push (labelKey r f.negativeId .dupNeg) b ctx)⟩ : Point Key))
      oldLam Events.refl
    have path := Events.follow (p := (⟨env,(e,ctx)⟩ : Point Key)) oldPush lamPath
    simpa only [oldPushEvent,oldLamEvent] using path
  · have pushPath := Events.follow (target := labelKey r f.negativeId .dupNeg)
      (p := (⟨(f.before.nextId+b.toNat)::env,(.port (f.before.nextId+b.toNat) 2,ctx)⟩ : Point Key))
      newPush Events.refl
    have path := Events.lam (p := (⟨env,(e,ctx)⟩ : Point Key)) newLam pushPath
    simpa only [newLamEvent,newPushEvent] using path

end S8S10.PortOrigin.NativeLamFrontierChunk
