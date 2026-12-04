import S8S10.TraceSourceJoin

namespace S8S10.PortOrigin.TraceContactCommit

open SourceHistoryJoin (Contact)
open TraceSourceJoin (contacts)
open Schedule (Trace)

private theorem frame_answer (fire : RefFire o r f u) (bit : f.action.pairing = some b) :
    o r f.positiveId f.negativeId = b := by
  cases fire with
  | fire active rhs =>
    simp only [frameOf,actionOf] at bit ⊢
    split at bit <;> cases bit <;> rfl

/-- A contact extracted from a real execution is a live positive-negative
    fan pair in its own pre-state, and its recorded bit is the oracle's bit
    at those actual principals. -/
theorem realized (path : Trace (RefFire o) fs r u) :
    ∀ c ∈ contacts r.past fs, HistoryOracle.LiveFan c.state c.positive c.negative ∧
      o c.state c.positive c.negative = c.answer := by
  induction path with
  | nil => simp [contacts]
  | @cons s f v fs z edge _ ih =>
    have net : f.before = s.net := by cases edge; rfl
    have hist : v.past = f :: s.past := by cases edge; rfl
    intro c mem
    cases bit : f.action.pairing with
    | none => exact ih c (by simpa [contacts,bit,hist] using mem)
    | some b =>
      have cases_ : c = ⟨s,f.positiveId,f.negativeId,b⟩ ∨ c ∈ contacts v.past fs := by
        simpa [contacts,bit,net,hist] using mem
      rcases cases_ with rfl | later
      · exact ⟨SourcePrefixReplay.fan_active edge bit,frame_answer edge bit⟩
      · exact ih c later

end S8S10.PortOrigin.TraceContactCommit
