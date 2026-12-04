import S8S10.RepeatedLocalHistory

namespace S8S10.PortOrigin.SourceDisjointHistory

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (step run step_body step_fn step_arg)
open RepeatedLocalHistory (subtree)

/-- Addresses lie in different subtrees as soon as their common prefix ends. -/
def Apart (p q : Addr) : Prop := ¬ p <+: q ∧ ¬ q <+: p

private theorem apart_tail (h : Apart (d :: p) (d :: q)) : Apart p q := by
  simpa [Apart] using h

private theorem var_step (m k d p) : step (.var m k) (d :: p) = none := by cases d <;> rfl
private theorem lam_fn (m b p) : step (.lam m b) (.fn :: p) = none := rfl
private theorem lam_arg (m b p) : step (.lam m b) (.arg :: p) = none := rfl
private theorem app_body (m f a p) : step (.app m f a) (.body :: p) = none := by cases f <;> rfl

/-- One legal contraction outside the cut preserves its entire optional marked
    subtree. This also covers a cut that is absent from the current tree. -/
theorem step_subtree (apart : Apart p cut) (legal : step s p = some t) :
    subtree t cut = subtree s cut := by
  induction p generalizing s t cut with
  | nil => simp [Apart] at apart
  | cons d p ih =>
    cases cut with
    | nil => simp [Apart] at apart
    | cons e q =>
      cases s with
      | var => simp [var_step] at legal
      | lam m b =>
        cases d <;> simp only [step_body,lam_fn,lam_arg,Option.map_eq_some_iff,reduceCtorEq] at legal
        obtain ⟨b',hb,rfl⟩ := legal
        cases e <;> first | rfl | exact ih (cut := q) (apart_tail apart) hb
      | app m f a =>
        cases d <;> simp only [app_body,step_fn,step_arg,Option.map_eq_some_iff] at legal
        all_goals obtain ⟨v,hv,rfl⟩ := legal
        all_goals cases e <;> first | rfl | exact ih (cut := q) (apart_tail apart) hv

/-- Two enabled disjoint contractions can be taken in either order at their
    original addresses. The two results agree as marked trees. -/
theorem step_exchange (apart : Apart p cut) (left : step s p = some a)
    (right : step s cut = some b) : ∃ v, step a cut = some v ∧ step b p = some v := by
  induction p generalizing s a b cut with
  | nil => simp [Apart] at apart
  | cons d p ih =>
    cases cut with
    | nil => simp [Apart] at apart
    | cons e q =>
      cases s with
      | var => simp [var_step] at left
      | lam m body =>
        cases d <;> simp only [step_body,lam_fn,lam_arg,Option.map_eq_some_iff,reduceCtorEq] at left
        cases e <;> simp only [step_body,lam_fn,lam_arg,Option.map_eq_some_iff,reduceCtorEq] at right
        obtain ⟨a',ha,rfl⟩ := left
        obtain ⟨b',hb,rfl⟩ := right
        obtain ⟨v,hv,hw⟩ := ih (apart_tail apart) ha hb
        exact ⟨.lam m v,by simp [step_body,hv],by simp [step_body,hw]⟩
      | app m f x =>
        cases d <;> simp only [app_body,step_fn,step_arg,Option.map_eq_some_iff] at left
        all_goals cases e <;> simp only [app_body,step_fn,step_arg,Option.map_eq_some_iff] at right
        all_goals obtain ⟨a',ha,rfl⟩ := left
        all_goals obtain ⟨b',hb,rfl⟩ := right
        · obtain ⟨v,hv,hw⟩ := ih (apart_tail apart) ha hb
          exact ⟨.app m v x,by simp [step_fn,hv],by simp [step_fn,hw]⟩
        · exact ⟨.app m a' b',by simp [step_arg,hb],by simp [step_fn,ha]⟩
        · exact ⟨.app m b' a',by simp [step_fn,hb],by simp [step_arg,ha]⟩
        · obtain ⟨v,hv,hw⟩ := ih (apart_tail apart) ha hb
          exact ⟨.app m f v,by simp [step_arg,hv],by simp [step_arg,hw]⟩

theorem run_subtree (indep : ∀ p ∈ moves, Apart p cut) (legal : run s moves = some t) :
    subtree t cut = subtree s cut := by
  induction moves generalizing s with
  | nil => cases legal; rfl
  | cons p ps ih =>
    obtain ⟨u,fired,rest⟩ := Option.bind_eq_some_iff.mp legal
    exact (ih (fun q h => indep q (.tail _ h)) rest).trans (step_subtree (indep p (.head _)) fired)

/-- Move the cut contraction past an entire legal script. The replay uses
    exactly the same current-term addresses on the other side of the square. -/
theorem run_exchange (indep : ∀ p ∈ moves, Apart p cut) (legal : run s moves = some t)
    (selected : step s cut = some b) : ∃ v, run b moves = some v ∧ step t cut = some v := by
  induction moves generalizing s b with
  | nil => cases legal; exact ⟨_,rfl,selected⟩
  | cons p ps ih =>
    obtain ⟨u,fired,rest⟩ := Option.bind_eq_some_iff.mp legal
    obtain ⟨u',late,early⟩ := step_exchange (indep p (.head _)) fired selected
    obtain ⟨v,right,final⟩ := ih (fun q h => indep q (.tail _ h)) rest late
    exact ⟨v,by simp [run,early,right],final⟩

private theorem enabled_at (s : Marked) (cut : Addr) :
    (step s cut).isSome = ((subtree s cut).bind (fun v => step v [])).isSome := by
  induction cut generalizing s with
  | nil => simp [subtree]
  | cons d q ih =>
    cases s with
    | var => cases d <;> rfl
    | lam m b => cases d <;> first | rfl | simpa [step_body,subtree] using ih b
    | app m f a =>
      cases d <;> first | simp [app_body,subtree] | skip
      · simpa [step_fn] using ih f
      · simpa [step_arg] using ih a

/-- Given the actual *late* contraction, move it before the legal script and
    replay that script to its original complete marked result. -/
theorem move_before (indep : ∀ p ∈ moves, Apart p cut) (legal : run s moves = some t)
    (late : step t cut = some v) : ∃ b, step s cut = some b ∧ run b moves = some v := by
  have enabled : (step s cut).isSome = (step t cut).isSome := by
    rw [enabled_at s,enabled_at t,run_subtree indep legal]
  obtain ⟨b,early⟩ := Option.isSome_iff_exists.mp (enabled.trans (by simp [late]))
  obtain ⟨w,replay,other⟩ := run_exchange indep legal early
  exact ⟨b,early, by rwa [Option.some.inj (other.symm.trans late)] at replay⟩

end S8S10.PortOrigin.SourceDisjointHistory
