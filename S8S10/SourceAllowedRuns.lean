import S8S10.SourceAllowedRunsCore
import S8S10.LampingBinderCut

namespace S8S10.PortOrigin.SourceAllowedRuns

open Schedule (Trace Steps Unlabelled Terminal InfiniteRun MaximalRun)
open HistoryOracle (LiveFan)

abbrev Admission := RefState → Nat → Nat → Bool → Prop

/-- An ordinary structural step is unconditional. A fan patch must satisfy
    the source observation at the two principals immediately before firing.
    Each step leaves its actual frame in the native history. -/
def Allowed (admits : Admission) (r : RefState) (f : Frame) (s : RefState) : Prop :=
  LampingReferenceTraces.AnyFire r f s ∧
    ∀ d, f.action.pairing = some d → admits r f.positiveId f.negativeId d

/-- Inspect just the actual fan commitments of a finite native run. -/
theorem trace_iff (raw : Trace LampingReferenceTraces.AnyFire fs r z) :
    Trace (Allowed admits) fs r z ↔ ∀ c ∈ TraceSourceJoin.contacts r.past fs,
      admits c.state c.positive c.negative c.answer := by
  constructor
  · intro run
    clear raw
    induction run with
    | nil => simp [TraceSourceJoin.contacts]
    | @cons r f s fs z one _ rest =>
      obtain ⟨⟨_,fire⟩,allowed⟩ := one
      have before : f.before = r.net := by cases fire; rfl
      have past : s.past = f :: r.past := by cases fire; rfl
      cases bit : f.action.pairing with
      | none => simpa [TraceSourceJoin.contacts,bit,← past] using rest
      | some d => simpa [TraceSourceJoin.contacts,bit,← past,before] using And.intro (allowed d bit) rest
  · induction raw with
    | nil => exact fun _ => .nil
    | @cons r f s fs z edge _ ih =>
      obtain ⟨old,fire⟩ := edge
      have before : f.before = r.net := by cases fire; rfl
      have past : s.past = f :: r.past := by cases fire; rfl
      intro each
      refine .cons ⟨⟨old,fire⟩,fun d bit => ?_⟩ (ih ?_)
      · exact each ⟨r,f.positiveId,f.negativeId,d⟩ (by simp [TraceSourceJoin.contacts,bit,before])
      · intro c h
        exact each c (by unfold TraceSourceJoin.contacts; exact List.mem_append_right _ (past ▸ h))

/-- An independently specified answer relation may admit zero, one or two
    patches. This lemma applies where it singles out the witness oracle. -/
theorem step_iff (fixed : ∀ p n, LiveFan r p n → ∀ d, admits r p n d ↔ d = o r p n) :
    Allowed admits r f s ↔ RefFire o r f s := by
  constructor
  · rintro ⟨⟨_,edge⟩,allowed⟩
    exact LampingReadingSpec.switch_at edge fun d bit =>
      ((fixed _ _ (SourcePrefixReplay.fan_active edge bit) d).mp (allowed d bit)).symm
  · intro edge
    refine ⟨⟨o,edge⟩,fun d bit => ?_⟩
    apply (fixed _ _ (SourcePrefixReplay.fan_active edge bit) d).mpr
    cases edge
    simp only [frameOf,actionOf] at bit ⊢
    split at bit <;> cases bit <;> rfl

end S8S10.PortOrigin.SourceAllowedRuns
