import S8S10.NativeAppCopyProducerCorridor
import S8S10.NativeResidentReadSurvival
import S8S10.PassiveReadNormal

/-! A producer-generated APP argument restoration survives arbitrary later
native activity outside the selected branch and its two fronts. -/
namespace S8S10.PortOrigin.NativeAppCopySurvivingCorridor

open NativeAppCopyPorts (appCopy)
open NativeBalancedFanRead (rawMove setStack)
open NativeRetainedFanNames (labelKey)
open NativeLamReadTrace (Trace)
open FanContext (Context)
open LampingReadbackConstruction (ForkKey)

/-- Only the selected APP copy and its two fronts are protected. The unused
APP branch is deliberately absent from this physical support. -/
def support (f : Frame) (b : Bool) : List Nat :=
  [f.before.nextId+b.toNat,f.before.nextId+2,f.before.nextId+3]

/-- Actual installation and producer history imply pop / APP.arg / push
restoration, even after any finite delay outside this selected support.
The incoming real producer-key head selects b; no final head, frame choice,
complete Check, or new read result is assumed. -/
theorem restoring_trace (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f u) (act : f.action = appCopy)
    (delay : Schedule.Trace (RefFire laterOracle) fs u v)
    (entry : u.net.HasWire e (.port (f.before.nextId+3) 0))
    (away : ∀ frame ∈ fs, e.away frame.positiveId frame.negativeId ∧
      ∀ n ∈ support f b, n ≠ frame.positiveId ∧ n ≠ frame.negativeId)
    (ctx : Context (Option ForkKey))
    (top : ctx (labelKey r f.positiveId .dupPos) = b::tail) (env : List Nat) :
    Trace (rawMove v.net (labelKey v)) ⟨env,(e,ctx)⟩ []
      ⟨env,(.port (f.before.nextId+2) 0,ctx)⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  have wfNew := fire.wellFormed wf
  obtain ⟨appLabel,negLabel,posLabel⟩ := NativeAppCopyPorts.installed_labels fire act wf b
  have appLive := PassiveReadNormal.label_live appLabel
  have negLive := PassiveReadNormal.label_live negLabel
  have posLive := PassiveReadNormal.label_live posLabel
  obtain ⟨argWire,resultWire⟩ := NativeAppCopyPorts.installed_wires fire act b
  have keepPop := NativeResidentReadSurvival.layer_trace delay wfNew posLive entry
    (fun frame mem => ⟨(away frame mem).1,(away frame mem).2 _ (by simp [support])⟩) ctx
  let mid := setStack ctx (labelKey r f.positiveId .dupPos) tail
  have keepApp := NativeResidentReadSurvival.layer_trace delay wfNew appLive
    (resultWire.elim Or.inr Or.inl)
    (fun frame mem => ⟨(away frame mem).2 _ (by simp [support]),
      (away frame mem).2 _ (by simp [support])⟩) mid
  have keepPush := NativeResidentReadSurvival.layer_trace delay wfNew negLive argWire
    (fun frame mem => ⟨(away frame mem).2 _ (by simp [support]),
      (away frame mem).2 _ (by simp [support])⟩) mid
  obtain ⟨pop,app,push⟩ := NativeAppCopyProducerCorridor.restoring_layers_of_steps
    closed pre fire act wf entry ctx top
  exact .follow (keepPop.trans pop) (.app_arg (keepApp.trans app) (.follow (keepPush.trans push) .refl))

end S8S10.PortOrigin.NativeAppCopySurvivingCorridor
