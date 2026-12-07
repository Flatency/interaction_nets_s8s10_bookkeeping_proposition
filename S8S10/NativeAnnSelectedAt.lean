import S8S10.NativeReadCorridorObservation
import S8S10.NativeKeyedBetaFrontier
import S8S10.NativeAnnLayerAdapter

namespace S8S10.PortOrigin.NativeAnnSelectedAt
open NativeReadCorridorObservation (Visit)
open NativeKeyedBetaFrontier (SelectedAt)
open NativeBalancedFanRead (rawMove action)
open NativeOrdinaryComponentRead (classify)

variable [DecidableEq K] {key : Nat → Tag → K}

abbrev appView (j : Nat) : Readback.View := .application (.port j 0) (.port j 1)

/-- An eager APP is identified by its physical function/argument pair;
a frozen LAPP has a different function socket. -/
theorem result_iff (label : Readback.label g j = some .app) :
    Readback.mate g e = some (.port j 2) ↔ (rawMove g key e st).1 = appView j := by
  constructor
  · intro h; simp [rawMove,h,label,action,classify]
  · intro h
    unfold rawMove at h
    cases m : Readback.mate g e with
    | none => simp [m] at h
    | some near =>
      cases near with
      | pin p => simp [m] at h
      | port n slot =>
        cases lab : Readback.label g n with
        | none => simp [m,lab,action,classify] at h
        | some tag =>
          cases tag <;> rcases slot with _|_|_|k <;>
            simp [m,lab,action,classify] at h ⊢
          case app.succ.succ.zero => exact h
          case dupPos.zero =>
            cases hs : st (key n .dupPos) <;> simp [hs] at h

theorem selected_visit (label : Readback.label g j = some .app)
    (site : SelectedAt g key j fuel st e p out q) :
    ∃ n frames, Visit (rawMove g key) (appView j) n (e,st) p frames (q,out) := by
  induction site with
  | here hit => exact ⟨0,[],.here ((result_iff label).mp hit)⟩
  | body guard mv _ ih =>
    obtain ⟨n,f,last⟩ := ih
    have keep := fun h => guard ((result_iff label).mpr ((congrArg Prod.fst mv).trans h))
    exact ⟨_,_,.step mv keep .body last⟩
  | fn guard mv _ ih =>
    obtain ⟨n,f,last⟩ := ih
    have keep := fun h => guard ((result_iff label).mpr ((congrArg Prod.fst mv).trans h))
    exact ⟨_,_,.step mv keep .fn last⟩
  | arg guard mv _ ih =>
    obtain ⟨n,f,last⟩ := ih
    have keep := fun h => guard ((result_iff label).mpr ((congrArg Prod.fst mv).trans h))
    exact ⟨_,_,.step mv keep .arg last⟩
  | follow guard mv _ ih =>
    obtain ⟨n,f,last⟩ := ih
    have keep := fun h => guard ((result_iff label).mpr ((congrArg Prod.fst mv).trans h))
    exact ⟨_,_,.step mv keep .follow last⟩

theorem visit_selected (label : Readback.label g j = some .app)
    (visit : Visit (rawMove g key) (appView j) n cur p frames cut) :
    SelectedAt g key j (n+1) cur.2 cur.1 p cut.2 cut.1 := by
  induction visit with
  | here hit => exact .here ((result_iff label).mpr hit)
  | step mv keep child _ ih =>
    have guard := fun h => keep ((congrArg Prod.fst mv).symm.trans ((result_iff label).mp h))
    cases child
    · exact .body guard mv ih
    · exact .fn guard mv ih
    · exact .arg guard mv ih
    · exact .follow guard mv ih

/-- The sharper simulation also restores the arrival stack, before the
kept layer inspects it. -/
theorem fire_stack_layers
    (wf : r.net.WellFormed nativeSignature bd) (step : RefFire o r f s)
    (ann : f.action = actionOf .dupPos .dupNeg true)
    (same : NativeRetainedFanNames.labelKey r f.positiveId .dupPos =
      NativeRetainedFanNames.labelKey r f.negativeId .dupNeg) :
    NativeReadCorridorObservation.StackLayers
      (rawMove r.net (NativeRetainedFanNames.labelKey r))
      (rawMove s.net (NativeRetainedFanNames.labelKey s))
      (NativeAnnRetainedLayer.Survivor r.net bd f.positiveId f.negativeId) := by
  have keys := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire i j a b rhs active rule =>
    obtain rfl := congrArg Action.positive ann
    obtain rfl := congrArg Action.negative ann
    have decision : o r i j = true := by
      have pair := congrArg Action.pairing ann
      simpa only [frameOf,actionOf,Bool.and_self,beq_self_eq_true,ite_true,Option.some.injEq] using pair
    change nativeRhs (o r i j) .dupPos .dupNeg = some rhs at rule
    rw [decision,NativeAnnSplice.native_patch] at rule
    cases rule
    intro e st valid
    obtain ⟨n,p,_,skip,move,children⟩ := NativeAnnLayerAdapter.layer_exact wf active same keys valid st
    exact ⟨n,p,skip,move,children⟩

/-- The stronger observation preserves all opened physical lambda
frames, not just the selected APP and its arriving stack. -/
theorem fire_iff_visit
    (wf : r.net.WellFormed nativeSignature [.neg]) (step : RefFire o r f s)
    (ann : f.action = actionOf .dupPos .dupNeg true)
    (same : NativeRetainedFanNames.labelKey r f.positiveId .dupPos =
      NativeRetainedFanNames.labelKey r f.negativeId .dupNeg)
    (visible : NativeReadCorridorObservation.Visible target) :
    (∃ k q, Visit (rawMove r.net (NativeRetainedFanNames.labelKey r)) target k (.pin 0,st) p frames (q,out)) ↔
    (∃ k q, Visit (rawMove s.net (NativeRetainedFanNames.labelKey s)) target k (.pin 0,st) p frames (q,out)) :=
  NativeReadCorridorObservation.iff_visit (fire_stack_layers wf step ann same) visible
    (show NativeAnnRetainedLayer.Survivor r.net [.neg] f.positiveId f.negativeId (.pin 0) from ⟨trivial,rfl⟩)

/-- For an actual same-key annihilation, every selected visit to a
surviving APP has the same source syntax path and full arriving context
on the other side. The inspected socket is the APP result in both
graphs; the two respective entrances are not required to be equal. -/
theorem fire_iff_selected
    (wf : r.net.WellFormed nativeSignature [.neg]) (step : RefFire o r f s)
    (ann : f.action = actionOf .dupPos .dupNeg true)
    (same : NativeRetainedFanNames.labelKey r f.positiveId .dupPos =
      NativeRetainedFanNames.labelKey r f.negativeId .dupNeg)
    (before : Readback.label r.net j = some .app) (after : Readback.label s.net j = some .app) :
    (∃ fuel q, SelectedAt r.net (NativeRetainedFanNames.labelKey r) j fuel st (.pin 0) p out q) ↔
    (∃ fuel q, SelectedAt s.net (NativeRetainedFanNames.labelKey s) j fuel st (.pin 0) p out q) := by
  have visible : NativeReadCorridorObservation.Visible (appView j) := trivial
  constructor
  · rintro ⟨_,_,site⟩
    obtain ⟨n,frames,seen⟩ := selected_visit before site
    obtain ⟨_,_,there⟩ := (fire_iff_visit wf step ann same visible (frames := frames)).mp ⟨n,_,seen⟩
    exact ⟨_,_,visit_selected after there⟩
  · rintro ⟨_,_,site⟩
    obtain ⟨n,frames,seen⟩ := selected_visit after site
    obtain ⟨_,_,there⟩ := (fire_iff_visit wf step ann same visible (frames := frames)).mpr ⟨n,_,seen⟩
    exact ⟨_,_,visit_selected before there⟩

end S8S10.PortOrigin.NativeAnnSelectedAt
