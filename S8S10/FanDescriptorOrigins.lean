import S8S10.FrontCopyFanHistory

namespace S8S10.PortOrigin.FanDescriptorOrigins

open GroupedRequestOrigins (History)
open ResidualRequests (Descriptor originalBinder)

/-- A front can acquire a different dynamic history at COMM. Its lexical
    request, its role, and the origin of its dynamic binder survive the copy. -/
structure Agreement (front residual : Descriptor) : Prop where
  base : front.base = residual.base
  role : front.front = residual.front
  frontOrigin : originalBinder front.owner = front.base.owner
  residualOrigin : originalBinder residual.owner = residual.base.owner
  unmodified : front.owner = .source front.base.owner →
    residual.owner = .source residual.base.owner

private inductive Match : Option Descriptor → Option Descriptor → Prop
  | none : Match none none
  | some : Agreement f r → Match (some f) (some r)

private theorem asFront (h : Agreement f r) : Agreement f.asFront r.asFront :=
  ⟨h.base, rfl, h.frontOrigin, h.residualOrigin, h.unmodified⟩

private theorem interval_origin (parent obj : History) (sites : List Source.Addr) :
    originalBinder (parent.intervalBase sites obj) = originalBinder obj := by
  cases obj with
  | source => rfl
  | copy p u b =>
    change originalBinder (if p == parent && u == sites then b else .copy p u b) = _
    split <;> rfl

private theorem copy_origin (outer inner : Descriptor) (side : Bool) :
    originalBinder (FrontCopyFanHistory.copied outer inner side).owner = originalBinder inner.owner :=
  interval_origin _ _ _

private theorem copied (h : Agreement f r) (p q : Descriptor) (side : Bool) :
    Agreement (FrontCopyFanHistory.copied p f side) (q.copied r side) := by
  unfold Descriptor.copied
  split
  · exact ⟨h.base, h.role, (copy_origin ..).trans h.frontOrigin, h.residualOrigin, by
      intro impossible; cases impossible⟩
  · exact ⟨h.base, h.role, (copy_origin ..).trans h.frontOrigin,
      (copy_origin q r side).trans h.residualOrigin, by intro impossible; cases impossible⟩

private theorem born (hp : Agreement p q) (hn : Agreement n m) (slot : Nat) :
    Match (FrontCopyFanHistory.born p n slot) (ResidualRequests.born q m slot) := by
  match slot with
  | 0 | 1 => exact .some (copied hn ..)
  | 2 | 3 => exact .some (asFront hp)
  | _ + 4 => exact .none

private theorem mapFront (h : Match a b) :
    Match (a.map Descriptor.asFront) (b.map Descriptor.asFront) := by
  cases h with
  | none => exact .none
  | some h => exact .some (asFront h)

private theorem bind (h : Match a b) (step : ∀ f r, Agreement f r → Match (k f) (l r)) :
    Match (a.bind k) (b.bind l) := by
  cases h with
  | none => exact .none
  | some h => exact step _ _ h

private theorem advance (ih : ∀ id, Match (prior id) (other id)) (f : Frame) (id : Nat) :
    Match (FrontCopyFanHistory.advance prior f id) (ResidualRequests.advance other f id) := by
  unfold FrontCopyFanHistory.advance ResidualRequests.advance
  by_cases old : id < f.before.nextId
  · simp only [if_pos old]
    split <;> first | exact .none | exact ih id
  · simp only [if_neg old]
    cases h : f.action.pairing with
    | some bit =>
      cases bit with
      | true => exact .none
      | false =>
        apply bind (ih f.positiveId)
        intro _ _ hp
        apply bind (ih f.negativeId)
        exact fun _ _ hn => born hp hn _
    | none =>
      simp only
      split
      · exact mapFront (ih _)
      · split <;> first | exact mapFront (ih _) | exact .none

private theorem histories (base : Nat → Option SourceForkRequests.Request) (past : List Frame)
    (id : Nat) : Match (FrontCopyFanHistory.history base past id)
      (ResidualRequests.history base past id) := by
  induction past generalizing id with
  | nil =>
    simp only [FrontCopyFanHistory.history, ResidualRequests.history]
    cases base id with
    | none => exact .none
    | some q => exact .some ⟨rfl, rfl, rfl, rfl, fun h => h⟩
  | cons f _ ih => exact advance ih f id

private theorem matched_base (h : Match a b) : a.map Descriptor.base = b.map Descriptor.base := by
  cases h with
  | none => rfl
  | some h => exact congrArg some h.base

theorem history_base (base : Nat → Option SourceForkRequests.Request) (past : List Frame) (id : Nat) :
    (FrontCopyFanHistory.history base past id).map Descriptor.base =
      (ResidualRequests.history base past id).map Descriptor.base :=
  matched_base (histories base past id)

theorem requestAt_base (r : RefState) (id : Nat) :
    (FrontCopyFanHistory.requestAt r id).map Descriptor.base =
      (ResidualRequests.requestAt r id).map Descriptor.base :=
  history_base _ _ _

private theorem matched_front (h : Match (some f) other) : originalBinder f.owner = f.base.owner := by
  cases h with | some h => exact h.frontOrigin

private theorem matched_residual (h : Match other (some r)) : ∃ f, other = some f ∧ Agreement f r := by
  cases h with | some h => exact ⟨_, rfl, h⟩

variable {id : Nat}

theorem history_front_origin
    (hit : FrontCopyFanHistory.history base past id = some d) :
    originalBinder d.owner = d.base.owner := by
  have h := histories base past id
  rw [hit] at h
  exact matched_front h

theorem history_residual_origin
    (hit : ResidualRequests.history base past id = some d) :
    originalBinder d.owner = d.base.owner := by
  have h := histories base past id
  rw [hit] at h
  obtain ⟨_, _, ha⟩ := matched_residual h
  exact ha.residualOrigin

theorem front_origin (hit : FrontCopyFanHistory.requestAt r id = some d) :
    originalBinder d.owner = d.base.owner := history_front_origin hit

theorem residual_origin (hit : ResidualRequests.requestAt r id = some d) :
    originalBinder d.owner = d.base.owner := history_residual_origin hit

theorem agree (hit : ResidualRequests.requestAt r id = some d) :
    ∃ f, FrontCopyFanHistory.requestAt r id = some f ∧ Agreement f d := by
  have h : Match (FrontCopyFanHistory.requestAt r id) (ResidualRequests.requestAt r id) :=
    histories _ _ _
  rw [hit] at h
  exact matched_residual h

/-- An ancestry consisting of surviving nodes and single-fan spreads still
    has the exact initial owner, even if other fans have interacted. -/
theorem uncopied (path : SoleFanAncestry.ancestor past id = some i)
    (seed : base i = some q) :
    ∃ d, FrontCopyFanHistory.history base past id = some d ∧
      ResidualRequests.history base past id = some d ∧ d.base = q ∧ d.owner = .source q.owner := by
  induction past generalizing id with
  | nil =>
    cases Option.some.inj path
    exact ⟨.initial q, by simp [FrontCopyFanHistory.history, seed],
      by simp [ResidualRequests.history, seed], rfl, rfl⟩
  | cons f past ih =>
    simp only [SoleFanAncestry.ancestor] at path
    simp only [FrontCopyFanHistory.history, ResidualRequests.history,
      FrontCopyFanHistory.advance, ResidualRequests.advance]
    split at path
    · rename_i old
      split at path
      · contradiction
      · rename_i live
        simpa only [if_pos old, if_neg live] using ih path
    · rename_i fresh
      have plain : f.action.pairing = none := by
        cases h : f.action.pairing with
        | none => rfl
        | some b => simp [h] at path
      simp only [plain, Option.isSome_none, Bool.false_eq_true, if_false] at path
      simp only [if_neg fresh, plain]
      split at path
      · rename_i left
        obtain ⟨d, hf, hr, hb, ho⟩ := ih path
        exact ⟨d.asFront, by simp [left, hf], by simp [left, hr], hb, ho⟩
      · rename_i left
        split at path
        · rename_i right
          obtain ⟨d, hf, hr, hb, ho⟩ := ih path
          exact ⟨d.asFront, by simp [left, right, hf], by simp [left, right, hr], hb, ho⟩
        · contradiction

/-- Distinct lexical owners decide both comparisons even after earlier
    COMM interactions have copied travelling fronts. -/
theorem distinct (hp : ResidualRequests.requestAt r p = some d)
    (hn : ResidualRequests.requestAt r n = some e) (hne : d.base.owner ≠ e.base.owner) :
    FrontCopyFanHistory.compareRequests r p n = false ∧
      ResidualRequests.compareRequests r p n = false := by
  obtain ⟨f, hf, af⟩ := agree hp
  obtain ⟨g, hg, ag⟩ := agree hn
  have front : f.owner ≠ g.owner := by
    intro eq
    apply hne
    rw [← af.base, ← ag.base, ← af.frontOrigin, ← ag.frontOrigin, eq]
  have residual : d.owner ≠ e.owner := by
    intro eq
    apply hne
    rw [← af.residualOrigin, ← ag.residualOrigin, eq]
  simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hf, hg,
    ResidualRequests.compareRequests, ResidualRequests.keyAt, hp, hn, front, residual]

end S8S10.PortOrigin.FanDescriptorOrigins
