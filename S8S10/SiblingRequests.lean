import S8S10.NativeResidualRequests
import S8S10.RepeatedRecognition

namespace S8S10.PortOrigin.SiblingRequests

open RepeatedRecognition (atBirth survived)
open ResidualRequests (history advance requestAt keyAt compareRequests)

/-- The two actual output fronts of a single LAM spread both survived until
    the current cut. The source name of their parent is immaterial here. -/
inductive Siblings (p n : Nat) : List Frame → Prop where
  | birth : atBirth f p n → Siblings p n (f :: past)
  | keep : survived f p n → Siblings p n past → Siblings p n (f :: past)

theorem of_birthKey (key : RepeatedRecognition.birthKey past p n = some k) : Siblings p n past := by
  induction past with
  | nil => contradiction
  | cons f past ih =>
    rw [RepeatedRecognition.birthKey] at key
    split at key
    · exact .birth (by assumption)
    · split at key
      · exact .keep (by assumption) (ih key)
      · contradiction

theorem descriptors (pair : Siblings p n past) :
    history base past p = history base past n := by
  induction pair with
  | @birth f past atB =>
    obtain ⟨pos,neg,ep,en⟩ := RepeatedRecognition.atBirth_layout.mp atB
    rw [ep,en]
    have pnew : ¬ f.before.nextId + 2 < f.before.nextId := by omega
    have nnew : ¬ f.before.nextId + 3 < f.before.nextId := by omega
    cases bit : f.action.pairing with
    | none => simp [history,advance,pnew,nnew,bit,pos,neg]
    | some b => cases b <;> simp [history,advance,pnew,nnew,bit,ResidualRequests.born]
  | keep live _ ih =>
    obtain ⟨pm,nm,px,py,nx,ny⟩ := live
    simpa [history,advance,Net.lt_nextId_of_mem pm,Net.lt_nextId_of_mem nm,px,py,nx,ny] using ih

/-- Conditional on a common birth and a live encounter. The lexical validity
    theorem for compiled inputs supplies a real parent descriptor, ruling out
    an equality of two failed lookups. -/
theorem candidate_ann (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (active : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) (siblings : Siblings p n r.past) :
    compareRequests r p n = true := by
  obtain ⟨d,found,_,_⟩ := NativeResidualRequests.live_fan closed pre active.2.1 (.inl rfl)
  have same : requestAt r p = requestAt r n := descriptors siblings
  simp [compareRequests,keyAt,← same,found]

end S8S10.PortOrigin.SiblingRequests
