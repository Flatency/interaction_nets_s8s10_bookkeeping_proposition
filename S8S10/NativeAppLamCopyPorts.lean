import S8S10.NativeAppCopyPorts
import S8S10.NativeResidentReadSurvival
import S8S10.NativeLamIdentityPorts
import S8S10.PassiveReadNormal

/-! A real APP-copy argument front subsequently consumed by real LAM-copy.
The installed branch b passes through retained APP b and fresh lambda b
before entering the fresh negative body front on the same branch b. -/
namespace S8S10.PortOrigin.NativeAppLamCopyPorts

open NativeAppCopyPorts (appCopy)
open NativeLamCopyPorts (lambdaCopy)
open NativeBalancedFanRead (rawMove action)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open FanContext (Context push)
open NativeLamReadTrace (Trace)

/-- An APP and a positive front cannot be either member of a LAM/negative-fan
active pair. Real unique labels supply every noncollision needed below. -/
theorem no_collisions (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    (fa.before.nextId + b.toNat ≠ fl.positiveId ∧
      fa.before.nextId + b.toNat ≠ fl.negativeId) ∧
    (fa.before.nextId + 3 ≠ fl.positiveId ∧
      fa.before.nextId + 3 ≠ fl.negativeId) := by
  obtain ⟨app,_,pos⟩ := NativeAppCopyPorts.installed_labels appFire appAct wf b
  obtain ⟨lam,neg⟩ := NativeLamIdentityPorts.old_labels lamFire lamAct (appFire.wellFormed wf)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro eq
    rw [eq,lam] at app
    cases app
  · intro eq
    rw [eq,neg] at app
    cases app
  · intro eq
    rw [eq,lam] at pos
    cases pos
  · intro eq
    rw [eq,neg] at pos
    cases pos

/-- Both the selected APP and its positive result front survive the second
actual firing; no independent fresh-ID guards are required. -/
theorem survivors (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    (fa.before.nextId + b.toNat,Tag.app) ∈ v.net.nodes ∧
    (fa.before.nextId + 3,Tag.dupPos) ∈ v.net.nodes := by
  obtain ⟨appAway,posAway⟩ := no_collisions appFire appAct lamFire lamAct wf b
  obtain ⟨app,_,pos⟩ := NativeAppCopyPorts.installed_labels appFire appAct wf b
  exact ⟨NativeResidentReadSurvival.resident_step lamFire
      (PassiveReadNormal.label_live app) appAway.1 appAway.2,
    NativeResidentReadSurvival.resident_step lamFire
      (PassiveReadNormal.label_live pos) posAway.1 posAway.2⟩

/-- The three wires follow from the two real installers and retention. The
only connection premise identifies which actual newborn request is copied. -/
theorem branch_wires (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (contact : fl.negativeId = fa.before.nextId + 2) (b : Bool) :
    v.net.HasWire (.port (fa.before.nextId + 3) (b.toNat + 1))
      (.port (fa.before.nextId + b.toNat) 2) ∧
    v.net.HasWire (.port (fa.before.nextId + b.toNat) 1)
      (.port (fl.before.nextId + b.toNat) 0) ∧
    v.net.HasWire (.port (fl.before.nextId + b.toNat) 2)
      (.port (fl.before.nextId + 3) (b.toNat + 1)) := by
  obtain ⟨appAway,posAway⟩ := no_collisions appFire appAct lamFire lamAct wf b
  obtain ⟨arg,result⟩ := NativeAppCopyPorts.installed_wires appFire appAct b
  have request : u.net.HasWire (.port (fa.before.nextId + b.toNat) 1)
      (.port fl.negativeId (b.toNat + 1)) := by simpa only [contact] using arg
  exact ⟨NativeResidentReadSurvival.wire_step lamFire
      (result.elim Or.inr Or.inl) posAway appAway,
    NativeLamIdentityPorts.branch_entry_wire lamFire lamAct (appFire.wellFormed wf) b request appAway,
    (NativeLamCopyPorts.installed_wires lamFire lamAct b).2⟩

/-- All three wire observations are exact mates in the actual final net. -/
theorem branch_mates (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (contact : fl.negativeId = fa.before.nextId + 2) (b : Bool) :
    Readback.mate v.net (.port (fa.before.nextId + 3) (b.toNat + 1)) =
      some (.port (fa.before.nextId + b.toNat) 2) ∧
    Readback.mate v.net (.port (fa.before.nextId + b.toNat) 1) =
      some (.port (fl.before.nextId + b.toNat) 0) ∧
    Readback.mate v.net (.port (fl.before.nextId + b.toNat) 2) =
      some (.port (fl.before.nextId + 3) (b.toNat + 1)) := by
  have regular := FanNativeWires.Regular.of_wellFormed
    (lamFire.wellFormed (appFire.wellFormed wf))
  obtain ⟨app,lam,body⟩ := branch_wires appFire appAct lamFire lamAct wf contact b
  exact ⟨ReadbackSockets.mate_of_wire regular app,
    ReadbackSockets.mate_of_wire regular lam,ReadbackSockets.mate_of_wire regular body⟩

/-- The retained APP and positive front retain their tags; the second
installer supplies the fresh lambda and negative body-front tags. -/
theorem branch_labels (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (b : Bool) :
    Readback.label v.net (fa.before.nextId + b.toNat) = some .app ∧
    Readback.label v.net (fa.before.nextId + 3) = some .dupPos ∧
    Readback.label v.net (fl.before.nextId + b.toNat) = some .lam ∧
    Readback.label v.net (fl.before.nextId + 3) = some .dupNeg := by
  have regular := FanNativeWires.Regular.of_wellFormed
    (lamFire.wellFormed (appFire.wellFormed wf))
  obtain ⟨app,pos⟩ := survivors appFire appAct lamFire lamAct wf b
  obtain ⟨lam,_,neg⟩ := NativeLamCopyPorts.installed_labels lamFire lamAct (appFire.wellFormed wf) b
  exact ⟨ReadbackSockets.label_of_mem regular app,ReadbackSockets.label_of_mem regular pos,lam,neg⟩

/-- The actual APP argument and lambda body preserve the incoming context;
the new negative front then pushes precisely their common branch b on its
real retained key. No equality to another producer key is assumed here. -/
theorem branch_layers (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (contact : fl.negativeId = fa.before.nextId + 2) (b : Bool)
    (ctx : Context (Option ForkKey)) :
    rawMove v.net (labelKey v) (.port (fa.before.nextId + 3) (b.toNat + 1)) ctx =
      (.application (.port (fa.before.nextId + b.toNat) 0)
        (.port (fa.before.nextId + b.toNat) 1),ctx) ∧
    rawMove v.net (labelKey v) (.port (fa.before.nextId + b.toNat) 1) ctx =
      (.abstraction (fl.before.nextId + b.toNat),ctx) ∧
    rawMove v.net (labelKey v) (.port (fl.before.nextId + b.toNat) 2) ctx =
      (.follow (.port (fl.before.nextId + 3) 0),
        push (labelKey v (fl.before.nextId + 3) .dupNeg) b ctx) := by
  obtain ⟨appMate,lamMate,fanMate⟩ := branch_mates appFire appAct lamFire lamAct wf contact b
  obtain ⟨appLabel,_,lamLabel,fanLabel⟩ := branch_labels appFire appAct lamFire lamAct wf b
  refine ⟨?_,?_,?_⟩
  · simp only [rawMove,appMate,appLabel,Option.map_some,action,NativeOrdinaryComponentRead.classify]
  · simp only [rawMove,lamMate,lamLabel,Option.map_some,action,NativeOrdinaryComponentRead.classify]
  · cases b <;> simp only [rawMove,fanMate,fanLabel,Option.map_some] <;> rfl

/-- The resulting actual lexical path enters the selected fresh lambda,
then pushes its same branch at the new negative body front. -/
theorem branch_trace (appFire : RefFire o r fa u) (appAct : fa.action = appCopy)
    (lamFire : RefFire o u fl v) (lamAct : fl.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (contact : fl.negativeId = fa.before.nextId + 2) (b : Bool)
    (env : List Nat) (ctx : Context (Option ForkKey)) :
    Trace (rawMove v.net (labelKey v))
      ⟨env,(.port (fa.before.nextId + 3) (b.toNat + 1),ctx)⟩ [fl.before.nextId + b.toNat]
      ⟨(fl.before.nextId + b.toNat)::env,(.port (fl.before.nextId + 3) 0,
        push (labelKey v (fl.before.nextId + 3) .dupNeg) b ctx)⟩ := by
  obtain ⟨app,lam,fan⟩ := branch_layers appFire appAct lamFire lamAct wf contact b ctx
  exact .app_arg app (.lam (owners := []) lam (.follow fan .refl))

end S8S10.PortOrigin.NativeAppLamCopyPorts
