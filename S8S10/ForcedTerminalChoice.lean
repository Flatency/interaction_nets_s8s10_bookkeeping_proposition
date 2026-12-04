import S8S10.FixedReference
import S8S10.Problem

namespace S8S10.PortOrigin.ForcedTerminalChoice

/-- Switch oracle on a fan step when both select this particular patch. -/
private theorem copy_step (step : RefFire witness r f u) (choice : f.action.pairing = some bit)
    (equal : o r f.positiveId f.negativeId = bit) : RefFire o r f u := by
  cases step with
  | @fire i j a b rhs active patch =>
    change (actionOf a b (witness r i j)).pairing = some bit at choice
    have same : o r i j = witness r i j := by
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · exact equal.trans (by simpa [actionOf,fan] using choice.symm)
      · simp [actionOf,fan] at choice
    have fire := RefFire.fire (oracle := o) active (same ▸ patch)
    simpa only [frameOf,same] using fire

/-- Every oracle with this one answer admits exactly these frames on the
    indicated continuation. It reaches the same terminal native history. -/
theorem terminal_continuation (step : RefFire witness r f u) (choice : f.action.pairing = some bit)
    (tail : Schedule.Trace (RefFire witness) fs u last) (off : ∀ e ∈ fs, e.action.pairing = none)
    (stop : Schedule.Terminal (RefStep witness) last) (same : o r f.positiveId f.negativeId = bit) :
    Schedule.Trace (RefFire o) (f :: fs) r last ∧ Schedule.Terminal (RefStep o) last :=
  ⟨.cons (copy_step step choice same) (FixedReference.switch_trace tail off o),
    (ref_terminal_iff o last).mpr ((ref_terminal_iff witness last).mp stop)⟩

/-- A fan decision with a witness suffix containing no more fan meetings
    is ruled out as soon as that suffix halts without a correct observation.
    The oracle before reaching the given history is unrestricted. -/
theorem excludes (adequate : ReferenceAdequate meaning o obs) (closed : t.Closed)
    (reach : Schedule.Steps (RefStep o) k (refInit A t) r)
    (step : RefFire witness r f u) (choice : f.action.pairing = some bit)
    (tail : Schedule.Trace (RefFire witness) fs u last)
    (off : ∀ e ∈ fs, e.action.pairing = none) (stop : Schedule.Terminal (RefStep witness) last)
    (bad : ¬ ∃ v, obs.denotes last v ∧ t.NormalFormOf v) :
    o r f.positiveId f.negativeId ≠ bit := by
  intro same
  obtain ⟨_,prefixRun,_⟩ := reach.labels
  obtain ⟨suffix,halted⟩ := terminal_continuation step choice tail off stop same
  exact bad (adequate.sound closed (prefixRun.append suffix).steps halted)

end S8S10.PortOrigin.ForcedTerminalChoice
