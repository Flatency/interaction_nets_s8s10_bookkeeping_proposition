import S8S10.FiniteHistoryOracle

namespace S8S10.PortOrigin.HistoryOracle

/-- Native steps with no default for an uncovered fan. Ordinary rules carry
    no pairing field. A fan rule must carry the exact bit supplied by query. -/
def VerifiedFire (r : RefState) (f : Frame) (u : RefState) : Prop :=
  (∃ o, RefFire o r f u) ∧ ∀ c, f.action.pairing = some c →
    query r f.positiveId f.negativeId = some c

abbrev VerifiedStep := Schedule.Unlabelled VerifiedFire

private theorem bit_of_fire (step : RefFire o r f u) (bit : f.action.pairing = some c) :
    o r f.positiveId f.negativeId = c := by
  cases step with
  | @fire p n a b rhs active selected =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      simpa [frameOf,actionOf] using bit
    · simp [frameOf,actionOf,fan] at bit

/-- The very same frame and successor can be replayed for every fallback.
    Non-fan rules ignore that argument; on fans the source query fixes it. -/
theorem VerifiedFire.replay (checked : VerifiedFire r f u) (fallback : Oracle) :
    RefFire (extend fallback) r f u := by
  obtain ⟨⟨o, step⟩,ok⟩ := checked
  cases step with
  | @fire p n a b rhs active selected =>
    have action : actionOf a b (o r p n) = actionOf a b (extend fallback r p n) := by
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        have hit := ok (o r p n) (by rfl)
        change query r p n = some (o r p n) at hit
        simp [extend,hit]
      · simp [actionOf,fan]
    have same : frameOf o r p n a b = frameOf (extend fallback) r p n a b :=
      congrArg (Frame.mk r.net p n) action
    have rhsSame := (Lineage.actual_patch a b (extend fallback r p n)).symm.trans
      ((congrArg (fun act : Action => nativeRhs (act.pairing.getD false) a b) action.symm).trans
        (Lineage.actual_patch a b (o r p n)))
    rw [same]
    exact .fire active (rhsSame.trans selected)

theorem verifiedFire_iff_replay : VerifiedFire r f u ↔ ∀ fallback, RefFire (extend fallback) r f u := by
  constructor
  · exact VerifiedFire.replay
  · intro allRuns
    let constant := fun (v : Bool) => (fun _ _ _ => v : Oracle)
    refine ⟨⟨_,allRuns (constant false)⟩,fun c bit => ?_⟩
    have h := bit_of_fire (allRuns (constant (!c))) bit
    cases found : query r f.positiveId f.negativeId with
    | some v => simpa [extend,found] using congrArg some h
    | none => cases c <;> simp [extend,found,constant] at h

theorem replay_verified (pre : Schedule.Steps VerifiedStep k r u) (fallback : Oracle) :
    Schedule.Steps (RefStep (extend fallback)) k r u := by
  induction pre with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨f,step⟩ := edge
    exact .cons ⟨f,step.replay fallback⟩ ih

private theorem past_mono (pre : Schedule.Steps (RefStep o) k r u) : r.past ⊆ u.past := by
  induction pre with
  | nil => exact fun _ h => h
  | cons edge _ ih =>
    obtain ⟨_,fire⟩ := edge
    cases fire
    exact fun _ mem => ih (List.mem_cons_of_mem _ mem)

private theorem fan_active (step : RefFire o r f u) (paired : f.action.pairing = some c) :
    ActiveAt nativeSignature f.before f.positiveId f.negativeId .dupPos .dupNeg := by
  cases step with
  | @fire p n a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan; exact active
    · simp [frameOf, actionOf, fan] at paired

/-- All steps of a prefix ending at a first fan exposure are executable
    without asking any oracle for a default fan answer. -/
theorem verified_before_first (pre : Schedule.Steps (RefStep o) k r u)
    (first : Trace.NoEarlierFan u) : Schedule.Steps VerifiedStep k r u := by
  induction pre with
  | nil => exact .nil
  | @cons a b k u edge tail ih =>
    obtain ⟨f,fire⟩ := edge
    have born : f ∈ b.past := by cases fire; simp
    exact .cons ⟨f, ⟨o,fire⟩, fun _ hit =>
      False.elim (first f (past_mono tail born) _ _ (fan_active fire hit))⟩ (ih first)

/-- Every first open meeting has its source-selected COMM continuation,
    starting at the original input in the partial relation itself. -/
theorem open_prefix_comm (pre : Schedule.Steps (RefStep o) k Trace.openStart r)
    (first : Trace.NoEarlierFan r) (pair : LiveFan r p n) :
    ∃ f u, VerifiedFire r f u ∧ f.positiveId = p ∧ f.negativeId = n ∧
      f.action.pairing = some false ∧ Schedule.Steps VerifiedStep (k+1) Trace.openStart u := by
  have hit := query_at_open pre first pair
  have d : extend o r p n = false := by simp [extend, hit]
  obtain ⟨patch, rule⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total .dupPos .dupNeg rfl rfl (extend o r p n))
  have next := RefFire.fire pair rule
  have bit : (frameOf (extend o) r p n .dupPos .dupNeg).action.pairing = some false := by
    simp [frameOf,actionOf,d]
  have checked : VerifiedFire r _ _ := ⟨⟨_,next⟩, fun _ picked => hit.trans (bit.symm.trans picked)⟩
  exact ⟨_,_,checked,rfl,rfl,bit,(verified_before_first pre first).snoc ⟨_,checked⟩⟩

end S8S10.PortOrigin.HistoryOracle
