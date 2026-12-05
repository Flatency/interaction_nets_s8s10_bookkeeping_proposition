import S8S10.NativeKeyedNfrc
import S8S10.NativeKeyedUseFrontier

/-! Actual beta/NFRC mixed histories. NFRC has no semantic guard;
beta requires only the existing selected-body residual checks on old reads. -/
namespace S8S10.PortOrigin.NativeKeyedBetaNfrcTrace
open NativeBalancedFanRead (rawRead)
open Schedule (Trace Steps)
abbrev Key := Option LampingReadbackConstruction.ForkKey

/-- Old-cursor obligations only. Quantification covers the read fuel chosen
by preceding physical steps; no successor term or successor read is assumed. -/
def BodyReady (r : RefState) (f : Frame) (ctx : FanContext.Context Key) : Prop :=
  ∀ fuel t, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t →
    NativeKeyedUseFrontier.Residual r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId fuel [] ctx (.pin 0)

/-- An actual firing, supplemented only at beta by local body support.
This version retains the existing non-direct beta interface's scope. -/
def SupportedFire (o : Oracle) (ctx : FanContext.Context Key) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  RefFire o r f s ∧
    (f.action = ⟨.nfrcPos,.nfrcNeg,none⟩ ∨
      (f.action = ⟨.lam,.app,none⟩ ∧
        ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) ∧ BodyReady r f ctx))

theorem forget (run : Trace (SupportedFire o ctx) fs r s) : Trace (RefFire o) fs r s := by
  induction run with
  | nil => exact .nil
  | cons first _ ih => exact .cons first.1 ih

/-- Mixed keyed histories may start inside an ordinary-unreadable interval.
NFRC contributes zero; each beta contributes the old frontier's logical count,
which may be zero or greater than one. Counts add over the real trace. -/
theorem trace (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (SupportedFire o ctx) fs r s)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    ∃ count u outFuel, Steps Term.Beta count t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  induction run generalizing fuel t with
  | nil => exact ⟨0,t,fuel,.nil,old⟩
  | @cons r f v fs s first tail ih =>
    obtain ⟨fire,allowed⟩ := first
    rcases allowed with cancel | ⟨beta,nonidentity,bodies⟩
    · exact ih (fire.wellFormed wf) (NativeKeyedNfrc.fire_forward wf fire cancel old)
    · obtain ⟨u,k,steps,post⟩ := NativeKeyedUseFrontier.root_develop wf fire beta nonidentity old (bodies fuel t old)
      obtain ⟨m,w,l,more,last⟩ := ih (fire.wellFormed wf) post
      exact ⟨_+m,w,l,NativeKeyedBetaFrontier.steps_append steps more,last⟩

/-- A bounded composition requiring support only at the concrete old beta
fuel. The intervening post-NFRC read is derived, never supplied. -/
theorem cancel_then_beta (wf : r.net.WellFormed nativeSignature [.neg])
    (cancelStep : RefFire o r a v) (cancel : a.action = ⟨.nfrcPos,.nfrcNeg,none⟩)
    (betaStep : RefFire o v b s) (beta : b.action = ⟨.lam,.app,none⟩)
    (nonidentity : ¬ v.net.HasWire (.port b.positiveId 1) (.port b.positiveId 2))
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t)
    (bodies : NativeKeyedUseFrontier.Residual v.net (NativeRetainedFanNames.labelKey v)
      b.positiveId b.negativeId fuel [] ctx (.pin 0)) :
    ∃ u outFuel, Steps Term.Beta
      (NativeKeyedBetaFrontier.count v.net (NativeRetainedFanNames.labelKey v) b.negativeId fuel ctx (.pin 0)) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u :=
  NativeKeyedUseFrontier.root_develop (cancelStep.wellFormed wf) betaStep beta nonidentity
    (NativeKeyedNfrc.fire_forward wf cancelStep cancel old) bodies

/-- Pure cancellation corridors preserve the term without body premises. -/
theorem cancellations (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (RefFire o) fs r s)
    (only : ∀ f ∈ fs, f.action = ⟨.nfrcPos,.nfrcNeg,none⟩)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx (.pin 0) = some t) :
    rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx (.pin 0) = some t := by
  induction run with
  | nil => exact old
  | cons fire tail ih =>
    exact ih (fire.wellFormed wf) (fun f mem => only f (.tail _ mem))
      (NativeKeyedNfrc.fire_forward wf fire (only _ (.head _)) old)

end S8S10.PortOrigin.NativeKeyedBetaNfrcTrace
