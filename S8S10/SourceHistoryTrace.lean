import S8S10.SourceHistoryCompletion

namespace S8S10.PortOrigin.SourceHistoryTrace

open Schedule (Trace Steps)
open IdentityForkReplay (oracle Covered)
open IdentityForkOracle (combined)
open SourceHistoryCompletion (Supported)
open FrontCopyFanHistory (compareRequests)

/-- Compare at each step's actual pre-net and accumulated history. -/
private def BitsFrom (o : Oracle) (past : List Frame) : List Frame → Prop
  | [] => True
  | f :: fs =>
    (∀ b, f.action.pairing = some b → o ⟨f.before,past⟩ f.positiveId f.negativeId = b) ∧
      BitsFrom o (f :: past) fs

private theorem bits (path : Trace (RefFire o) fs r u) : BitsFrom o r.past fs := by
  induction path with
  | nil => trivial
  | cons edge _ ih =>
    cases edge with
    | @fire i j a b rhs live patch =>
      refine ⟨?_,ih⟩
      intro d paired
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        exact Option.some.inj paired
      · simp [frameOf,actionOf,fan] at paired

/-- Recover coverage from agreement of two complete executions, using only
    their frames. The unknown parts of their oracles choose opposite bits. -/
private theorem covered_of_bits {provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s}
    (first : BitsFrom (oracle provide (fun _ _ _ => false)) past fs)
    (second : BitsFrom (oracle provide (fun _ _ _ => true)) past fs) : Covered past fs := by
  induction fs generalizing past with
  | nil => trivial
  | cons f fs ih =>
    refine ⟨?_,ih first.2 second.2⟩
    intro paired
    obtain ⟨b,action⟩ := Option.isSome_iff_exists.mp paired
    have eq := (first.1 b action).trans (second.1 b action).symm
    let r : RefState := ⟨f.before,past⟩
    change oracle provide _ r _ _ = oracle provide _ r _ _ at eq
    cases old : HistoryOracle.locate r f.positiveId f.negativeId with
    | some s => exact Or.inl rfl
    | none =>
      cases fresh : IdentityForkRecognition.locate r f.positiveId f.negativeId with
      | some data => exact Or.inr rfl
      | none => simp [oracle,combined,HistoryOracle.queryWith,old,IdentityForkOracle.query,fresh] at eq

private theorem to_candidate {provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s}
    (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire (oracle provide fallback)) fs r u) (covered : Covered r.past fs) :
    Trace (RefFire compareRequests) fs r u := by
  induction path generalizing k with
  | nil => exact .nil
  | @cons r f mid fs u edge _ ih =>
    obtain ⟨domain,more⟩ := covered
    have before : f.before = r.net := by cases edge; rfl
    rw [before] at domain
    have actual : RefFire compareRequests r f mid := by
      cases edge with
      | @fire i j a b rhs live patch =>
        by_cases fan : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl,rfl⟩ := fan
          have ans : combined provide r i j = some (compareRequests r i j) :=
            (IdentityForkOracle.combined_answer provide ct pre).mpr ⟨domain rfl,rfl⟩
          have eq : oracle provide fallback r i j = compareRequests r i j := by simp [oracle,ans]
          simpa only [frameOf,eq] using (RefFire.fire (oracle := compareRequests) live (eq ▸ patch))
        · exact FixedReference.switch_nonfan (.fire live patch) (by simp [frameOf,actionOf,fan]) _
    have past : mid.past = f :: r.past := by cases edge; rfl
    exact .cons actual (ih (pre.snoc ⟨_,actual⟩) (past ▸ more))

/-- Two extreme totalizations suffice. A finite trace from a candidate-
    reachable prefix works under both exactly when every fan action in its
    candidate replay is justified by the recognized source domain. -/
theorem extremes_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) :
    (Trace (RefFire (oracle provide (fun _ _ _ => false))) fs r u ∧
     Trace (RefFire (oracle provide (fun _ _ _ => true))) fs r u) ↔
      Trace (RefFire compareRequests) fs r u ∧ Covered r.past fs := by
  constructor
  · rintro ⟨first,second⟩
    have covered := covered_of_bits (bits first) (bits second)
    exact ⟨to_candidate ct pre first covered,covered⟩
  · rintro ⟨path,covered⟩
    exact ⟨IdentityForkReplay.replay ct pre path covered provide _,IdentityForkReplay.replay ct pre path covered provide _⟩

/-- After this check the developments and fallback may both be varied,
    including at every later covered crossing of the same finite trace. -/
theorem all_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    (∀ provide fallback, Trace (RefFire (oracle provide fallback)) fs r u) ↔
      Trace (RefFire compareRequests) fs r u ∧ Covered r.past fs := by
  constructor
  · intro all
    exact (extremes_iff ct pre HistoryOracle.witness).mp ⟨all _ _,all _ _⟩
  · rintro ⟨path,covered⟩
    exact IdentityForkReplay.replay ct pre path covered

/-- A source-checked reference step. The term and a native frame suffice:
    each fan commitment needs a finite binding witness for its actual bit. -/
def Checked (t : Term) (r : RefState) (f : Frame) (u : RefState) : Prop :=
  (∃ o, RefFire o r f u) ∧ ∀ bit, f.action.pairing = some bit → Supported t r f.positiveId f.negativeId bit

private theorem replay_checked (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (step : Checked t r f u) (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (fallback : Oracle) : RefFire (oracle provide fallback) r f u := by
  obtain ⟨⟨o,edge⟩,justified⟩ := step
  cases edge with
  | @fire i j a b rhs live patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      have selected : oracle provide fallback r i j = o r i j :=
        SourceHistoryCompletion.stable ct pre (justified _ rfl) provide fallback
      have actual := RefFire.fire (oracle := oracle provide fallback) live (selected ▸ patch)
      simpa only [frameOf,selected] using actual
    · exact FixedReference.switch_nonfan (.fire live patch) (by simp [frameOf,actionOf,fan]) _

/-- A reachability prefix under this completion makes the induction local.
    Starting at compilation it is always the empty prefix. -/
theorem replay_checked_trace (ct : t.Closed)
    (pre : Steps (RefStep (oracle provide fallback)) k (refInit A t) r)
    (path : Trace (Checked t) fs r u) : Trace (RefFire (oracle provide fallback)) fs r u := by
  induction path generalizing k with
  | nil => exact .nil
  | cons step _ ih =>
    have actual := replay_checked ct pre step provide fallback
    exact .cons actual (ih (pre.snoc ⟨_,actual⟩))

private theorem check_frames (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) (covered : Covered r.past fs) :
    Trace (Checked t) fs r u := by
  induction path generalizing k with
  | nil => exact .nil
  | @cons r f mid fs u edge _ ih =>
    obtain ⟨hit,more⟩ := covered
    have before : f.before = r.net := by cases edge; rfl
    have past : mid.past = f :: r.past := by cases edge; rfl
    refine .cons ⟨⟨_,edge⟩,?_⟩ (ih (pre.snoc ⟨_,edge⟩) (past ▸ more))
    intro bit action
    rw [before] at hit
    have chosen := (bits (.cons edge .nil)).1 bit action
    rw [before] at chosen
    exact (SourceHistoryCompletion.combined_iff HistoryOracle.witness ct pre).mp
      ((IdentityForkOracle.combined_answer _ ct pre).mpr ⟨hit (by simp [action]),chosen⟩)

/-- An intrinsic finite reference trace is exactly the common behavior of
    the two opposite completions. No implementation or reachability premise
    occurs on either side. The equality is on frames and the full endpoint. -/
theorem checked_iff_extremes (ct : t.Closed) (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) :
    Trace (Checked t) fs (refInit A t) u ↔
      Trace (RefFire (oracle provide (fun _ _ _ => false))) fs (refInit A t) u ∧
      Trace (RefFire (oracle provide (fun _ _ _ => true))) fs (refInit A t) u := by
  constructor
  · intro path
    exact ⟨replay_checked_trace ct .nil path,replay_checked_trace ct .nil path⟩
  · intro both
    obtain ⟨path,covered⟩ := (extremes_iff ct .nil provide).mp both
    exact check_frames ct .nil path covered

/-- Source-side totality is needed only at live pairs reachable through
    already justified steps. This property does not mention a total oracle. -/
def CompleteAt (A : Placement) (t : Term) : Prop :=
  ∀ {fs r p n}, Trace (Checked t) fs (refInit A t) r → HistoryOracle.LiveFan r p n →
    ∃ bit, Supported t r p n bit

/-- Precisely when this source obligation holds, the checked relation admits
    every native step at every checked prefix, for every completion.
    Ordinary interactions require no binding evidence. -/
theorem complete_iff (ct : t.Closed) :
    CompleteAt A t ↔ ∀ {fs r f u}, Trace (Checked t) fs (refInit A t) r →
      ∀ provide fallback, RefFire (oracle provide fallback) r f u → Checked t r f u := by
  constructor
  · intro total fs r f u path provide fallback edge
    have prior := (replay_checked_trace (provide := provide) (fallback := fallback) ct .nil path).steps
    refine ⟨⟨_,edge⟩,?_⟩
    cases edge with
    | @fire i j a b rhs live patch =>
      intro d paired
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        obtain ⟨bit,evidence⟩ := total path live
        have sourceBit := SourceHistoryCompletion.stable ct prior evidence provide fallback
        have frameBit : oracle provide fallback r i j = d := Option.some.inj paired
        exact sourceBit.symm.trans frameBit ▸ evidence
      · simp [frameOf,actionOf,fan] at paired
  · intro accepts fs r p n path pair
    let o := oracle HistoryOracle.witness (fun _ _ _ => false)
    obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (o r p n))
    have edge := RefFire.fire (oracle := o) pair rule
    exact ⟨_,(accepts path _ _ edge).2 _ rfl⟩

end S8S10.PortOrigin.SourceHistoryTrace
