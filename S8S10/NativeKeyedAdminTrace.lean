import S8S10.NativeKeyedAdmin
import S8S10.NativeKeyedBetaNfrcTrace

namespace S8S10.PortOrigin.NativeKeyedAdminTrace
open NativeBalancedFanRead (rawRead)
open NativeKeyedBetaNfrcTrace (BodyReady Key)
open Schedule (Trace Steps)

/-- The previous beta/NFRC interface, with its control alternative widened
to every actual fan-free administrative rule. The body predicate is reused. -/
def SupportedFire (o : Oracle) (ctx : FanContext.Context Key) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  RefFire o r f s ∧
    (AffineAdminPatch.administrative f.action.positive f.action.negative = true ∨
      (f.action = ⟨.lam,.app,none⟩ ∧
        ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) ∧ BodyReady r f ctx))

theorem forget (run : Trace (SupportedFire o ctx) fs r s) : Trace (RefFire o) fs r s := by
  induction run with
  | nil => exact .nil
  | cons first _ ih => exact .cons first.1 ih

theorem of_nfrc (run : Trace (NativeKeyedBetaNfrcTrace.SupportedFire o ctx) fs r s) :
    Trace (SupportedFire o ctx) fs r s := by
  induction run with
  | nil => exact .nil
  | cons first _ ih =>
    refine .cons ⟨first.1,?_⟩ ih
    rcases first.2 with cancel|beta
    · exact .inl (by rw [cancel]; rfl)
    · exact .inr beta

/-- Controls contribute zero logical beta steps and may change reader fuel.
Beta contributes its finite old-frontier count, not one per physical firing. -/
theorem trace (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (SupportedFire o ctx) fs r s)
    (old : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) :
    ∃ count u outFuel, Steps Term.Beta count t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u := by
  induction run generalizing fuel t with
  | nil => exact ⟨0,t,fuel,.nil,old⟩
  | @cons r f v fs s first tail ih =>
    obtain ⟨fire,allowed⟩ := first
    rcases allowed with control | ⟨beta,nonidentity,bodies⟩
    · obtain ⟨k,post⟩ := (NativeKeyedAdmin.fire_root_equiv wf fire control).mp ⟨fuel,old⟩
      exact ih (fire.wellFormed wf) post
    · obtain ⟨u,k,steps,post⟩ := NativeKeyedUseFrontier.root_develop wf fire beta nonidentity old (bodies fuel t old)
      obtain ⟨m,w,l,more,last⟩ := ih (fire.wellFormed wf) post
      exact ⟨_+m,w,l,NativeKeyedBetaFrontier.steps_append steps more,last⟩

/-- Arbitrary pure administrative corridors, without ordinary reads. -/
theorem controls (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (RefFire o) fs r s)
    (only : ∀ f ∈ fs, AffineAdminPatch.administrative f.action.positive f.action.negative = true) :
    (∃ fuel, rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t) ↔
    (∃ fuel, rawRead s.net (NativeRetainedFanNames.labelKey s) fuel [] ctx (.pin 0) = some t) := by
  induction run with
  | nil => rfl
  | cons fire tail ih =>
    exact (NativeKeyedAdmin.fire_root_equiv wf fire (only _ (.head _))).trans
      (ih (fire.wellFormed wf) (fun f mem => only f (.tail _ mem)))

end S8S10.PortOrigin.NativeKeyedAdminTrace
