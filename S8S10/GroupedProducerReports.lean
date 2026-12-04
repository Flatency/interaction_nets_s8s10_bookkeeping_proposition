import S8S10.ProducerEventFamilies
import S8S10.FrozenSocketOrigins

namespace S8S10.PortOrigin.GroupedProducerReports

open CompleteKeyReference (Reports reader)
open CompleteMeetingKeys (Key)
open CompleteKeyDecisions (Selects)
open SourceTableSemantics (Fires)
open CopyScopeHistory (Pins developed)
open BindingChoice (select)

/-- A lexical negative fork and a positive producer for which the existing
    report has no row. No source script or proposed decision is tested here. -/
def eligible (t : Term) (g : Net Tag) (k : Key) : Bool :=
  (ProducerShellPorts.fromTree t g true k.1).isNone &&
    !(ProducerOperandPorts.recognized t g true k.1) && (ProducerForkPorts.request t g k.2).isSome

/-- Decode both actual native producers, then recover the source use groups
    from their ports. Arbitrary non-singleton branches are permitted. -/
def pins (t : Term) (g : Net Tag) (k : Key) : Option Pins := do
  guard (eligible t g k)
  let pair ← CompleteMeetingKeys.oldKey (SourcePlacementRecovery.fromGraph g) t g k
  FrozenSocketOrigins.inferred t g pair

def reports : Reports := fun t g k xs w =>
  ProducerEventFamilies.reports t g k xs w ∨ ∃ p, pins t g k = some p ∧ developed p t xs w

private theorem available (known : pins t g k = some p) : eligible t g k = true := by
  cases h : eligible t g k <;> first | rfl | simp [pins,h,guard,bind,Option.bind] at known

theorem old_missing (ct : t.Closed) (ok : eligible t g k = true)
    (old : ProducerEventFamilies.reports t g k xs w) (i j : Bool) : w i j = none := by
  simp only [eligible,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at ok
  exact ProducerEventFamilies.missing_positive ct ok.1.1 ok.1.2 ok.2 old i j

/-- A previously justified decision retains its whole report relation.
    In particular adding source evidence cannot add a contrary selection. -/
theorem retained (ct : t.Closed) (old : Selects ProducerEventFamilies.reports t g k d) :
    reports t g k xs w ↔ ProducerEventFamilies.reports t g k xs w := by
  refine ⟨?_,Or.inl⟩
  rintro (prev | ⟨p,known,_⟩)
  · exact prev
  · obtain ⟨_,w',reported,pick⟩ := old
    have yes := ((BindingChoice.select_eq_some_iff w' d).mp pick).1 false false
    simp [old_missing ct (available known) reported false false] at yes

/-- All source histories that can decide a newly decoded key select from
    the very same ordered four lists. Existence still requires a legal window. -/
theorem decision_iff (ct : t.Closed) (known : pins t g k = some p) :
    Selects reports t g k d ↔ (∃ xs, developed p t xs p.cells) ∧ select p.cells = some d := by
  constructor
  · rintro ⟨xs,w,(old | ⟨p',key,seen⟩),pick⟩
    · have yes := ((BindingChoice.select_eq_some_iff w d).mp pick).1 false false
      simp [old_missing ct (available known) old false false] at yes
    · cases Option.some.inj (key.symm.trans known)
      cases CopyScopeHistory.value seen
      exact ⟨⟨xs,seen⟩,pick⟩
  · rintro ⟨⟨xs,seen⟩,pick⟩
    exact ⟨xs,p.cells,.inr ⟨p,known,seen⟩,pick⟩

theorem trace (old : Schedule.Trace (Fires (reader ProducerEventFamilies.reports) t) fs r z) :
    Schedule.Trace (Fires (reader reports) t) fs r z :=
  SourceTableSemantics.mono_trace (fun ⟨k,name,seen⟩ => ⟨k,name,Or.inl seen⟩) old

end S8S10.PortOrigin.GroupedProducerReports
