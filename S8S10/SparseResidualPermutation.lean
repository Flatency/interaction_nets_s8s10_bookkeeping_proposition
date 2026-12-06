import S8S10.MarkedArgumentResiduals
import S8S10.SparseGroupedSource

namespace S8S10.PortOrigin.SparseResidualPermutation
open Development (Mark Marked)
open Source (Addr)
open MarkedArgumentResiduals (Same SameMark)
open FiniteSourceHistory (addresses step run)
open GroupedLambdaSockets (shells Sockets Shell)

private inductive Aligned (R : α → β → Prop) : List α → List β → Prop where
  | nil : Aligned R [] []
  | cons : R x y → Aligned R xs ys → Aligned R (x::xs) (y::ys)

private theorem Aligned.empty (h : Aligned R xs ys) : xs.isEmpty = ys.isEmpty := by
  cases h <;> rfl

private theorem Aligned.append (h : Aligned R xs ys) (j : Aligned R us vs) :
    Aligned R (xs++us) (ys++vs) := by
  induction h with
  | nil => exact j
  | cons h _ ih => exact .cons h ih

private theorem Aligned.flatMap (h : Aligned R xs ys)
    (eq : ∀ x y, R x y → Aligned S (f x) (g y)) :
    Aligned S (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact (eq _ _ h).append ih

private theorem Aligned.filterMap (h : Aligned R xs ys)
    (eq : ∀ x y, R x y → Option.Rel S (f x) (g y)) :
    Aligned S (xs.filterMap f) (ys.filterMap g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    have obs := eq _ _ h
    cases e : f _ <;> cases d : g _ <;> rw [e,d] at obs <;> cases obs
    · simpa [List.filterMap,e,d] using ih
    · simpa [List.filterMap,e,d] using Aligned.cons (by assumption) ih

private theorem on_list (xs : List α) (h : ∀ x, R x x) : Aligned R xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x) ih

private theorem path_lists (h : Same a b) : addresses a = addresses b := by
  induction h <;> simp_all [addresses]

private theorem subtree_pair (h : Same a b) (p : Addr) :
    Option.Rel Same (RepeatedLocalHistory.subtree a p) (RepeatedLocalHistory.subtree b p) := by
  cases p with
  | nil => simpa [RepeatedLocalHistory.subtree] using (Option.Rel.some h)
  | cons d p =>
    induction h generalizing d p with
    | var => exact .none
    | lam m h ih =>
      cases d <;> first | exact .none | skip
      cases p with
      | nil => simpa [RepeatedLocalHistory.subtree] using (Option.Rel.some h)
      | cons d p => exact ih d p
    | app m f a hf ha =>
      cases d with
      | body => exact .none
      | fn => cases p with | nil => simpa [RepeatedLocalHistory.subtree] using Option.Rel.some f | cons d p => exact hf d p
      | arg => cases p with | nil => simpa [RepeatedLocalHistory.subtree] using Option.Rel.some a | cons d p => exact ha d p

private theorem fork_eq (h : ∀ p, p ∈ l ↔ p ∈ r) :
    GroupedLambdaSockets.fork t use l = GroupedLambdaSockets.fork t use r := by
  unfold GroupedLambdaSockets.fork
  congr 1
  funext b
  congr 1
  apply List.filter_congr
  intro a _
  simp [h a]

private theorem accepts_eq (h : SameMark x y) :
    GroupedLambdaSockets.accepts t wanted x = GroupedLambdaSockets.accepts t wanted y := by
  unfold GroupedLambdaSockets.accepts
  rw [h.1]
  congr 1
  exact List.all_congr rfl (fun _ => fork_eq h.2)

private def ShellSame (x y : Shell) : Prop :=
  x.1 = y.1 ∧ SameMark x.2.1 y.2.1 ∧ Same x.2.2 y.2.2

private theorem shells_same (h : Same a b) :
    Aligned ShellSame (shells t a ticket region) (shells t b ticket region) := by
  unfold shells
  have paths : Aligned Eq (addresses a) (addresses b) := by
    rw [path_lists h]
    exact on_list _ (fun _ => rfl)
  apply paths.filterMap
  intro p q eq
  subst q
  by_cases regionOk : region.isPrefixOf p = true
  · have st := subtree_pair h p
    cases eo : RepeatedLocalHistory.subtree a p <;>
      cases en : RepeatedLocalHistory.subtree b p <;> rw [eo,en] at st <;> cases st
    · simp [regionOk]
    · rename_i left right st
      cases st with
      | var h => simp [regionOk]
      | app h _ _ => simp [regionOk]
      | lam m body =>
        have eq := accepts_eq (t := t) (wanted := ticket) m
        simp [regionOk,guard,eq]
        split
        · exact .some ⟨rfl,m,body⟩
        · exact .none
  · cases bad : region.isPrefixOf p <;> simp_all [guard]
    exact .none

private def LeafSame (x y : Addr × Mark) : Prop := x.1 = y.1 ∧ SameMark x.2 y.2

private theorem leaves_same (h : Same a b) (base : Addr) :
    Aligned LeafSame (LambdaSocketRows.leaves base a) (LambdaSocketRows.leaves base b) := by
  induction h generalizing base with
  | var m => exact .cons ⟨rfl,m⟩ .nil
  | lam _ _ ih => exact ih _
  | app _ _ _ hf ha => exact (hf _).append (ha _)

private def WireSame (x y : SparseGroupedSource.Wire) : Prop :=
  SameMark x.1 y.1 ∧ SameMark x.2 y.2

private theorem between_same (h : Same a b) {p q n o : Shell}
    (owner : ShellSame p q) (body : ShellSame n o) :
    Aligned WireSame (SparseGroupedSource.between a p n) (SparseGroupedSource.between b q o) := by
  unfold SparseGroupedSource.between
  have leaves := leaves_same body.2.2 (n.1 ++ [.body])
  rw [body.1] at leaves
  have paths : Aligned LeafSame (LambdaSocketRows.leaves (n.1 ++ [.body]) n.2.2)
      (LambdaSocketRows.leaves (o.1 ++ [.body]) o.2.2) := by simpa only [body.1] using leaves
  apply paths.filterMap
  rintro ⟨l,x⟩ ⟨r,y⟩ ⟨eq,marks⟩
  change l = r at eq
  subst r
  rw [h.erase_eq,owner.1]
  by_cases hit : (Source.binderAt b.erase l == some q.1) = true
  · simp [hit]
    exact ⟨marks,owner.2.1⟩
  · simp [hit]

private theorem candidates_same (h : Same a b) :
    Aligned ShellSame (SparseGroupedSource.candidates t a tickets) (SparseGroupedSource.candidates t b tickets) :=
  (on_list tickets (R := Eq) (fun _ => rfl)).flatMap (fun _ _ eq => by cases eq; exact shells_same h)

private theorem wires_same (h : Same a b) :
    Aligned WireSame (SparseGroupedSource.wires t a k i j) (SparseGroupedSource.wires t b k i j) := by
  unfold SparseGroupedSource.wires
  exact (candidates_same h).flatMap (fun _ _ owner =>
    (candidates_same h).flatMap (fun _ _ body => between_same h owner body))

theorem exposed_eq (h : Same a b) :
    SparseGroupedSource.exposed t a tickets = SparseGroupedSource.exposed t b tickets := by
  unfold SparseGroupedSource.exposed
  congr 1
  exact List.all_congr rfl (fun _ => by rw [(shells_same h).empty])

/-- The report may use different raw copy words. Cell availability and
nonemptiness are identical; no claim about literal payload equality. -/
theorem observe_support (h : Same a b) (k : Sockets) :
    (∀ i j, (SparseGroupedSource.observe t a k i j).isSome = (SparseGroupedSource.observe t b k i j).isSome) ∧
    (∀ i j, BindingChoice.binding (SparseGroupedSource.observe t a k) i j ↔
      BindingChoice.binding (SparseGroupedSource.observe t b k) i j) := by
  have eq (i j : Bool) := (wires_same (t := t) (k := k) (i := i) (j := j) h).empty
  refine ⟨?_,?_⟩ <;> intro i j
  · unfold SparseGroupedSource.observe
    rw [exposed_eq h,exposed_eq h]
    split <;> rfl
  · unfold BindingChoice.binding SparseGroupedSource.observe
    rw [exposed_eq h,exposed_eq h]
    split
    · simp only [Option.any_some,eq i j]
    · rfl

theorem select_eq (h : Same a b) (k : Sockets) :
    BindingChoice.select (SparseGroupedSource.observe t a k) =
      BindingChoice.select (SparseGroupedSource.observe t b k) := by
  have support := observe_support (t := t) h k
  have total : (∀ i j, (SparseGroupedSource.observe t a k i j).isSome = true) =
      (∀ i j, (SparseGroupedSource.observe t b k i j).isSome = true) := by
    simp only [support.1]
  have bound : BindingChoice.binding (SparseGroupedSource.observe t a k) =
      BindingChoice.binding (SparseGroupedSource.observe t b k) := by
    funext i j
    exact propext (support.2 i j)
  cases ha : BindingChoice.select (SparseGroupedSource.observe t a k) with
  | none =>
    cases hb : BindingChoice.select (SparseGroupedSource.observe t b k) with
    | none => rfl
    | some d =>
      have h₁ := (BindingChoice.select_eq_some_iff _ d).mp hb
      rw [← total,← bound] at h₁
      have h₂ := (BindingChoice.select_eq_some_iff _ d).mpr h₁
      rw [ha] at h₂
      cases h₂
  | some d =>
    have h₁ := (BindingChoice.select_eq_some_iff _ d).mp ha
    rw [total,bound] at h₁
    exact ((BindingChoice.select_eq_some_iff _ d).mpr h₁).symm

/-- The two source orders give the same sparse grouped decision. The
physical-to-source correspondence must still supply the chosen inner step. -/
theorem argument_residuals_select (h : step a p = some a') (b : Marked) (k : Sockets) :
    ∃ u, run (Development.inst b a) (MarkedArgumentResiduals.residuals p 0 b) = some u ∧
      BindingChoice.select (SparseGroupedSource.observe t u k) =
        BindingChoice.select (SparseGroupedSource.observe t (Development.inst b a') k) := by
  obtain ⟨u,legal,same⟩ := MarkedArgumentResiduals.argument_residuals h b
  exact ⟨u,legal,select_eq same k⟩


/-- In any surrounding marked term, a later sparse report can be read on
the reordered script, even after further common source contractions. -/
theorem reordered_report (h : step a p = some a') (b : Marked) (m n : Mark)
    (c : MarkedArgumentResiduals.Context) (k : Sockets)
    (tail : run (c.plug (Development.inst b a')) suffix = some endpoint) :
    ∃ u v,
      run (c.plug (.app m (.lam n b) a))
        (([] :: MarkedArgumentResiduals.residuals p 0 b).map (c.path ++ ·)) = some u ∧
      run u suffix = some v ∧
      (∀ i j, (SparseGroupedSource.observe t v k i j).isSome =
        (SparseGroupedSource.observe t endpoint k i j).isSome) ∧
      BindingChoice.select (SparseGroupedSource.observe t v k) =
        BindingChoice.select (SparseGroupedSource.observe t endpoint k) := by
  obtain ⟨_,u,replay,relation⟩ := MarkedArgumentResiduals.contextual_permute h b m n c
  obtain ⟨v,later,eq⟩ := MarkedArgumentResiduals.run_same relation.symm tail
  exact ⟨u,v,replay,later,(observe_support eq.symm k).1,select_eq eq.symm k⟩

end S8S10.PortOrigin.SparseResidualPermutation
