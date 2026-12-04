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

/-- Compare labelled steps only along prefixes already reached on one side. -/
def AgreesFrom {S L : Type} (seed : S) (E D : S → L → S → Prop) : Prop :=
  ∀ {k r}, Steps (Unlabelled D) k seed r → ∀ {f s}, E r f s ↔ D r f s

variable {S L : Type} {seed : S} {E D : S → L → S → Prop}

theorem AgreesFrom.traces (same : AgreesFrom seed E D)
    (pre : Steps (Unlabelled D) k seed r) : Trace E fs r s ↔ Trace D fs r s := by
  constructor
  · intro run
    induction run generalizing k with
    | nil => exact .nil
    | cons edge _ rest =>
      have one := (same pre).mp edge
      exact .cons one (rest (pre.snoc ⟨_,one⟩))
  · intro run
    induction run generalizing k with
    | nil => exact .nil
    | cons edge _ rest => exact .cons ((same pre).mpr edge) (rest (pre.snoc ⟨_,edge⟩))

theorem AgreesFrom.prefixes (same : AgreesFrom seed E D) :
    Steps (Unlabelled E) k seed r ↔ Steps (Unlabelled D) k seed r := by
  constructor <;> intro path <;> obtain ⟨fs,run,rfl⟩ := path.labels
  · exact ((same.traces .nil).mp run).steps
  · exact ((same.traces .nil).mpr run).steps

private theorem maximal_of_local {P Q : S → S → Prop}
    (map : ∀ {k r s}, Steps P k seed r → P r s → Q r s)
    (halt : ∀ {k r}, Steps P k seed r → Terminal P r → Terminal Q r)
    (run : MaximalRun P seed outcome) : MaximalRun Q seed outcome := by
  cases run with
  | finite path stop =>
    have move {r s n k} (pre : Steps P k seed r) (tail : Steps P n r s) : Steps Q n r s := by
      induction tail generalizing k with
      | nil => exact .nil
      | cons one _ rest => exact .cons (map pre one) (rest (pre.snoc one))
    exact .finite (move .nil path) (halt path stop)
  | infinite path =>
    obtain ⟨states,start,edges⟩ := path
    have reached (i : Nat) : Steps P i seed (states i) := by
      induction i with
      | zero => rw [start]; exact .nil
      | succ i ih => exact ih.snoc (edges i)
    exact .infinite ⟨states,start,fun i => map (reached i) (edges i)⟩

/-- Equality includes infinite outcomes, exact finite costs, and the full
    terminal state. No fairness or strong normalization premise is needed. -/
theorem AgreesFrom.maximal (same : AgreesFrom seed E D) :
    MaximalRun (Unlabelled E) seed out ↔ MaximalRun (Unlabelled D) seed out := by
  have atState {k r s} (pre : Steps (Unlabelled D) k seed r) :
      Unlabelled E r s ↔ Unlabelled D r s := exists_congr fun _ => same pre
  exact ⟨maximal_of_local (fun pre => (atState (same.prefixes.mp pre)).mp)
      (fun pre stop _ next => stop _ ((atState (same.prefixes.mp pre)).mpr next)),
    maximal_of_local (fun pre => (atState pre).mpr)
      (fun pre stop _ next => stop _ ((atState pre).mp next))⟩

end S8S10.PortOrigin.SourceAllowedRuns
