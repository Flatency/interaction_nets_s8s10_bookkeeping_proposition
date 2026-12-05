import S8S10.NativeAppCopyPorts
import S8S10.NativeAppCopyKeys
import S8S10.NativeAnnCorridor
import S8S10.NativeLamFanStack

/-! A producer-derived pop / ordinary APP argument / push corridor.
The two fan keys follow from the real APP-copy producer records. The bit
restored by the negative front is the bit selected by the actual positive
stack head, not a separately assumed final head or copy-frame bit. -/
namespace S8S10.PortOrigin.NativeAppCopyProducerCorridor

open NativeAppCopyPorts (appCopy)
open NativeBalancedFanRead (rawMove setStack)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)
open NativeLamReadTrace (Trace)

private theorem slot_eq (b : Bool) : NativeAnnCorridor.slot b = b.toNat + 1 := by
  cases b <;> rfl

private theorem restoring_layers_of_keys (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (negKey : labelKey u (f.before.nextId + 2) .dupNeg = labelKey r f.positiveId .dupPos)
    (posKey : labelKey u (f.before.nextId + 3) .dupPos = labelKey r f.positiveId .dupPos)
    (entry : u.net.HasWire e (.port (f.before.nextId + 3) 0))
    (ctx : Context (Option ForkKey))
    (top : ctx (labelKey r f.positiveId .dupPos) = b :: tail) :
    rawMove u.net (labelKey u) e ctx =
      (.follow (.port (f.before.nextId + 3) (b.toNat + 1)),
        setStack ctx (labelKey r f.positiveId .dupPos) tail) ∧
    rawMove u.net (labelKey u) (.port (f.before.nextId + 3) (b.toNat + 1))
      (setStack ctx (labelKey r f.positiveId .dupPos) tail) =
      (.application (.port (f.before.nextId + b.toNat) 0)
        (.port (f.before.nextId + b.toNat) 1),
        setStack ctx (labelKey r f.positiveId .dupPos) tail) ∧
    rawMove u.net (labelKey u) (.port (f.before.nextId + b.toNat) 1)
      (setStack ctx (labelKey r f.positiveId .dupPos) tail) =
      (.follow (.port (f.before.nextId + 2) 0),ctx) := by
  have mate := ReadbackSockets.mate_of_wire
    (FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)) entry
  have label := (NativeAppCopyPorts.installed_labels fire act wf b).2.2
  have pop : rawMove u.net (labelKey u) e ctx =
      (.follow (.port (f.before.nextId + 3) (b.toNat + 1)),
        setStack ctx (labelKey r f.positiveId .dupPos) tail) := by
    simpa only [rawMove,mate,label,Option.map_some,posKey,slot_eq,
      NativeLamFanStack.push_setStack_of_cons top] using
      NativeAnnCorridor.exit (labelKey r f.positiveId .dupPos) b
        (f.before.nextId + 3) (setStack ctx (labelKey r f.positiveId .dupPos) tail)
  obtain ⟨app,fan⟩ := NativeAppCopyPorts.argument_layers fire act wf b
    (setStack ctx (labelKey r f.positiveId .dupPos) tail)
  rw [negKey,NativeLamFanStack.push_setStack_of_cons top] at fan
  exact ⟨pop,app,fan⟩

private theorem restoring_trace_of_keys (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (negKey : labelKey u (f.before.nextId + 2) .dupNeg = labelKey r f.positiveId .dupPos)
    (posKey : labelKey u (f.before.nextId + 3) .dupPos = labelKey r f.positiveId .dupPos)
    (entry : u.net.HasWire e (.port (f.before.nextId + 3) 0))
    (ctx : Context (Option ForkKey))
    (top : ctx (labelKey r f.positiveId .dupPos) = b :: tail) (env : List Nat) :
    Trace (rawMove u.net (labelKey u)) ⟨env,(e,ctx)⟩ []
      ⟨env,(.port (f.before.nextId + 2) 0,ctx)⟩ := by
  obtain ⟨pop,app,fan⟩ := restoring_layers_of_keys fire act wf negKey posKey entry ctx top
  exact .follow pop (.app_arg app (.follow fan .refl))

/-- Both producer records are actual retained-history queries. The current
positive head chooses b; ordinary argument descent then pushes exactly b
on that same real key and restores the full original context. -/
theorem restoring_trace (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (left : record r f.positiveId .dupPos = some p)
    (right : record r f.negativeId .app = some n)
    (entry : u.net.HasWire e (.port (f.before.nextId + 3) 0))
    (ctx : Context (Option ForkKey))
    (top : ctx (labelKey r f.positiveId .dupPos) = b :: tail) (env : List Nat) :
    Trace (rawMove u.net (labelKey u)) ⟨env,(e,ctx)⟩ []
      ⟨env,(.port (f.before.nextId + 2) 0,ctx)⟩ := by
  obtain ⟨negKey,posKey⟩ := NativeAppCopyKeys.front_keys fire act left right
  exact restoring_trace_of_keys fire act wf negKey posKey entry ctx top env

/-- The three actual layers are separately exposed for preservation through
later firings which retain their endpoints. The middle context is the real
positive pop; neither its equality to the final context nor a final stack
head is assumed. -/
theorem restoring_layers_of_steps (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (entry : u.net.HasWire e (.port (f.before.nextId + 3) 0))
    (ctx : Context (Option ForkKey))
    (top : ctx (labelKey r f.positiveId .dupPos) = b :: tail) :
    rawMove u.net (labelKey u) e ctx =
      (.follow (.port (f.before.nextId + 3) (b.toNat + 1)),
        setStack ctx (labelKey r f.positiveId .dupPos) tail) ∧
    rawMove u.net (labelKey u) (.port (f.before.nextId + 3) (b.toNat + 1))
      (setStack ctx (labelKey r f.positiveId .dupPos) tail) =
      (.application (.port (f.before.nextId + b.toNat) 0)
        (.port (f.before.nextId + b.toNat) 1),
        setStack ctx (labelKey r f.positiveId .dupPos) tail) ∧
    rawMove u.net (labelKey u) (.port (f.before.nextId + b.toNat) 1)
      (setStack ctx (labelKey r f.positiveId .dupPos) tail) =
      (.follow (.port (f.before.nextId + 2) 0),ctx) := by
  obtain ⟨negKey,posKey⟩ := NativeAppCopyKeys.front_keys_of_steps closed pre fire act
  exact restoring_layers_of_keys fire act wf negKey posKey entry ctx top

/-- A closed compiled prefix supplies both parent producer records, so this
actual installer corridor requires no explicit history-name assumptions. -/
theorem restoring_trace_of_steps (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = appCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (entry : u.net.HasWire e (.port (f.before.nextId + 3) 0))
    (ctx : Context (Option ForkKey))
    (top : ctx (labelKey r f.positiveId .dupPos) = b :: tail) (env : List Nat) :
    Trace (rawMove u.net (labelKey u)) ⟨env,(e,ctx)⟩ []
      ⟨env,(.port (f.before.nextId + 2) 0,ctx)⟩ := by
  obtain ⟨negKey,posKey⟩ := NativeAppCopyKeys.front_keys_of_steps closed pre fire act
  exact restoring_trace_of_keys fire act wf negKey posKey entry ctx top env

end S8S10.PortOrigin.NativeAppCopyProducerCorridor
