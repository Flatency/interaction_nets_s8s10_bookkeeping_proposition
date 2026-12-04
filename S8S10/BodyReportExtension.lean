import S8S10.EagerBodyPins
import S8S10.EagerBodySources
import S8S10.GroupedResidualRegression

namespace S8S10.PortOrigin.BodyReportExtension

open SourceReportSchedules (Reports reader Selects)
open FiniteSourceHistory (initial run)
open PositiveReportSupport (confirmed)
open TerminalReportTables (Decisions)
open SourceTableSemantics (Fires Justifies)

/-- Take both checkpoints along one actual source history and keep the
    entire four-cell observation. The producer chooses the crossed arm. -/
def fresh : Reports := fun t g k xs w =>
  ∃ pins pre suf s u, EagerBodyPins.decode g k = some pins ∧ xs = pre ++ suf ∧
    run (initial t) pre = some s ∧ run s suf = some u ∧
    w = EagerBodySources.cells s u pins.owner.get pins.gate.get pins.body.get ∧ ∀ i j, (w i j).isSome = true

abbrev raw := DescendantWindowSpec.add GroupedResidualReports.raw fresh
abbrev meaning := confirmed raw

theorem raw_at_old (off : EagerBodyPins.decode g k = none) :
    raw t g k xs w ↔ GroupedResidualReports.raw t g k xs w := by
  refine ⟨?_,Or.inl⟩
  rintro (old | ⟨_,_,_,_,_,hit,_⟩)
  · exact old
  · simp [off] at hit

theorem confirmed_at_none (off : EagerBodyPins.decode g k = none) :
    meaning t g k xs w ↔ GroupedResidualReports.interpretation t g k xs w := by
  simp only [meaning,GroupedResidualReports.interpretation,confirmed,raw_at_old off]

theorem at_old (ct : t.Closed) (rd : GroupedResidualReports.raw t g k ys z) :
    meaning t g k xs w ↔ GroupedResidualReports.interpretation t g k xs w :=
  confirmed_at_none (EagerBodyPins.at_old ct rd)

theorem at_new (ct : t.Closed) (hit : EagerBodyPins.decode g k = some pins) :
    raw t g k xs w ↔ fresh t g k xs w := or_iff_right (EagerBodyPins.no_old ct hit)

theorem confirmed_at_new (ct : t.Closed) (hit : EagerBodyPins.decode g k = some pins) :
    meaning t g k xs w ↔ confirmed fresh t g k xs w := by
  simp only [meaning,confirmed,at_new ct hit]

/-- Confirmation quantifies all scripts at this key. The two producer
    domains are disjoint, so it also computes independently on each. -/
theorem partition (ct : t.Closed) : meaning t g k xs w ↔
    GroupedResidualReports.interpretation t g k xs w ∨ confirmed fresh t g k xs w := by
  cases eq : EagerBodyPins.decode g k with
  | none =>
    rw [confirmed_at_none eq]
    apply (or_iff_left _).symm
    rintro ⟨⟨_,_,_,_,_,hit,_⟩,_⟩
    simp [eq] at hit
  | some pins => exact (confirmed_at_new ct eq).trans (or_iff_right (fun old => EagerBodyPins.no_old ct eq old.1)).symm

theorem choices (ct : t.Closed) : Selects meaning t g k b ↔ Selects GroupedResidualReports.interpretation t g k b ∨
    Selects (confirmed fresh) t g k b := by
  constructor
  · rintro ⟨ps,w,rd,sel⟩
    rcases (partition ct).mp rd with old | new_
    · exact .inl ⟨ps,w,old,sel⟩
    · exact .inr ⟨ps,w,new_,sel⟩
  · rintro (⟨ps,w,rd,sel⟩ | ⟨ps,w,rd,sel⟩)
    · exact ⟨ps,w,(partition ct).mpr (.inl rd),sel⟩
    · exact ⟨ps,w,(partition ct).mpr (.inr rd),sel⟩

theorem preserves (ct : t.Closed) : GroupedResidualRegression.Preserves GroupedResidualReports.interpretation meaning t g := by
  rintro k b ⟨_,_,_,old,_⟩
  simp only [Selects,at_old ct old.1]

theorem trace (ct : t.Closed) (path : Schedule.Trace (Fires (reader GroupedResidualReports.interpretation) t) fs r z) :
    Schedule.Trace (Fires (reader meaning) t) fs r z := by
  induction path with
  | nil => exact .nil
  | cons e _ ih =>
    refine .cons ⟨e.1,?_⟩ ih
    intro b paid
    obtain ⟨xs,w,⟨k,named,old⟩,selected⟩ := e.2 b paid
    exact ⟨xs,w,⟨k,named,(partition ct).mpr (.inl old)⟩,selected⟩

theorem certificate (ct : t.Closed) (old : Decisions GroupedResidualReports.interpretation A t fs z) :
    Decisions meaning A t fs z := GroupedResidualRegression.certificate (preserves ct) old

theorem schedules (ct : t.Closed) (old : Decisions GroupedResidualReports.interpretation A t fs z) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader meaning) t)
      (Fires (reader GroupedResidualReports.interpretation) t) :=
  GroupedResidualRegression.schedules ct (preserves ct) old

end S8S10.PortOrigin.BodyReportExtension
