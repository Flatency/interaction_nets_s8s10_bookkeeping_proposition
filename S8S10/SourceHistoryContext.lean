import S8S10.FiniteSourceHistory
import S8S10.ReferenceExamples

namespace S8S10.PortOrigin.SourceHistoryContext

open Development (Mark Marked)
open FiniteSourceHistory (Reach step step_fn step_arg step_body run)

/-- The variable head persists when either marked operand is reduced. -/
def wrap (outer inner head : Mark) (k : Nat) (left right : Marked) : Marked :=
  .app outer (.app inner (.var head k) left) right

theorem split_step
    (h : step (wrap outer inner head k left right) p = some t) :
    (∃ q l, p = .fn :: .arg :: q ∧ step left q = some l ∧ t = wrap outer inner head k l right) ∨
    (∃ q r, p = .arg :: q ∧ step right q = some r ∧ t = wrap outer inner head k left r) := by
  unfold wrap at h
  cases p with
  | nil => simp [step, RepeatedSource.stepAt] at h
  | cons dir p =>
    cases dir with
    | body => simp [step, RepeatedSource.stepAt] at h
    | arg =>
      rw [step_arg, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      exact Or.inr ⟨p, r, rfl, hr, rfl⟩
    | fn =>
      rw [step_fn, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      cases p with
      | nil => simp [step, RepeatedSource.stepAt] at hu
      | cons dir q =>
        cases dir with
        | body => simp [step, RepeatedSource.stepAt] at hu
        | fn =>
          rw [step_fn, Option.map_eq_some_iff] at hu
          obtain ⟨_, hv, _⟩ := hu
          cases q <;> simp [step, RepeatedSource.stepAt] at hv
        | arg =>
          rw [step_arg, Option.map_eq_some_iff] at hu
          obtain ⟨l, hl, rfl⟩ := hu
          exact Or.inl ⟨q, l, rfl, hl, rfl⟩

def leftPath : Source.Addr → Option Source.Addr
  | .fn :: .arg :: q => some q
  | _ => none

def rightPath : Source.Addr → Option Source.Addr
  | .arg :: q => some q
  | _ => none

/-- Filtering the actual schedule retains the order and address of each
operand's contractions, including repeated contractions at the same address. -/
theorem project_run (h : run (wrap outer inner head k left right) ps = some target) :
    ∃ l r, target = wrap outer inner head k l r ∧
      run left (ps.filterMap leftPath) = some l ∧ run right (ps.filterMap rightPath) = some r := by
  induction ps generalizing left right with
  | nil =>
    simp only [run, Option.some.injEq] at h
    exact ⟨left, right, h.symm, rfl, rfl⟩
  | cons p ps ih =>
    cases hs : step (wrap outer inner head k left right) p with
    | none => simp [run, hs] at h
    | some u =>
      have hr : run u ps = some target := by simpa [run, hs] using h
      rcases split_step hs with ⟨q, v, rfl, hv, rfl⟩ | ⟨q, v, rfl, hv, rfl⟩
      · obtain ⟨l, r, ht, hl, hr⟩ := ih hr
        exact ⟨l, r, ht, by simpa [leftPath, run, hv] using hl, hr⟩
      · obtain ⟨l, r, ht, hl, hr⟩ := ih hr
        exact ⟨l, r, ht, hl, by simpa [rightPath, run, hv] using hr⟩

/-- An address in the current syntax selects the same ordinary contraction
regardless of the provenance marks on the input. -/
private def ordinaryStep (s : Term) (p : Source.Addr) : Option Term :=
  match s, p with
  | .app (.lam b) a, [] => some (b.instantiate a)
  | .lam b, .body :: q => (ordinaryStep b q).map .lam
  | .app f a, .fn :: q => (ordinaryStep f q).map (.app · a)
  | .app f a, .arg :: q => (ordinaryStep a q).map (.app f)
  | _, _ => none

private theorem erase_step (s : Marked) (p : Source.Addr) :
    (step s p).map Marked.erase = ordinaryStep s.erase p := by
  induction s generalizing p with
  | var m k =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> rfl
  | lam m b ih =>
    cases p with
    | nil => rfl
    | cons dir q =>
      cases dir <;> first | rfl | skip
      rw [step_body]
      change _ = (ordinaryStep b.erase q).map Term.lam
      rw [← ih]
      cases step b q <;> rfl
  | app m f a ihf iha =>
    cases p with
    | nil =>
      cases f <;> first | rfl | skip
      exact congrArg some (Development.erase_inst ..)
    | cons dir q =>
      cases dir with
      | body => cases f <;> rfl
      | fn =>
        rw [step_fn]
        have e : ordinaryStep (Marked.app m f a).erase (.fn :: q) =
            (ordinaryStep f.erase q).map (.app · a.erase) := by cases f <;> rfl
        rw [e, ← ihf]
        cases step f q <;> rfl
      | arg =>
        rw [step_arg]
        have e : ordinaryStep (Marked.app m f a).erase (.arg :: q) =
            (ordinaryStep a.erase q).map (.app f.erase) := by cases f <;> rfl
        rw [e, ← iha]
        cases step a q <;> rfl

/-- Replay the *identical* address sequence after changing the original marks.
This permits observations relative to a component's own source address space. -/
theorem replay_same_addresses (he : s.erase = s'.erase) (h : run s ps = some t) :
    ∃ t', run s' ps = some t' ∧ t.erase = t'.erase := by
  induction ps generalizing s s' with
  | nil =>
    simp only [run, Option.some.injEq] at h
    exact ⟨s', rfl, h ▸ he⟩
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [run, hs] at h
    | some u =>
      have e := (erase_step s p).trans ((congrArg (ordinaryStep · p) he).trans (erase_step s' p).symm)
      cases hs' : step s' p with
      | none => simp [hs, hs'] at e
      | some u' =>
        simp only [hs, hs', Option.map_some, Option.some.injEq] at e
        obtain ⟨t', hr, ht⟩ := ih e (by simpa [run, hs] using h)
        exact ⟨t', by simpa [run, hs'] using hr, ht⟩

open FiniteSourceHistory (initial initial_erase)

/-- Project a real, canonically marked whole-source history and replay its exact
operand schedules using each operand's own canonical addresses. -/
theorem canonical_project_run {left right : Term}
    (h : run (initial (.app (.app (.var k) left) right)) ps = some target) :
    ∃ l r, run (initial left) (ps.filterMap leftPath) = some l ∧
      run (initial right) (ps.filterMap rightPath) = some r ∧
      target.erase = .app (.app (.var k) l.erase) r.erase := by
  generalize hs : initial (.app (.app (.var k) left) right) = s at h
  have he := hs ▸ initial_erase (.app (.app (.var k) left) right)
  cases s with
  | var => cases he
  | lam => cases he
  | app m f a =>
    cases f with
    | var => cases he
    | lam => cases he
    | app n head b =>
      cases head with
      | lam => cases he
      | app => cases he
      | var mh index =>
        simp only [Marked.erase, Term.app.injEq, Term.var.injEq] at he
        obtain ⟨⟨rfl, hb⟩, ha⟩ := he
        obtain ⟨l, r, rfl, hl, hr⟩ := project_run (outer := m) (inner := n) (head := mh) h
        obtain ⟨l', hl', el⟩ := replay_same_addresses (hb.trans (initial_erase left).symm) hl
        obtain ⟨r', hr', er⟩ := replay_same_addresses (ha.trans (initial_erase right).symm) hr
        exact ⟨l', r', hl', hr', by simp [wrap, Marked.erase, el, er]⟩

/-- Project either operand's marked history from any interleaving. The equalities
retain all node origins and copy trails in both complete subtrees. -/
theorem project (h : Reach (wrap outer inner head k left right) target) :
    ∃ l r, target = wrap outer inner head k l r ∧ Reach left l ∧ Reach right r := by
  generalize hs : wrap outer inner head k left right = src at h
  induction h generalizing left right with
  | refl => exact ⟨left, right, hs.symm, .refl _, .refl _⟩
  | cons first _ ih =>
    cases hs
    rcases split_step first with ⟨q, u, _, hl, rfl⟩ | ⟨q, u, _, hr, rfl⟩
    · obtain ⟨l, r, ht, lsteps, rsteps⟩ := ih rfl
      exact ⟨l, r, ht, .cons hl lsteps, rsteps⟩
    · obtain ⟨l, r, ht, lsteps, rsteps⟩ := ih rfl
      exact ⟨l, r, ht, lsteps, .cons hr rsteps⟩

private theorem project_lam (h : Reach (.lam binder body) target) :
    ∃ b, target = .lam binder b ∧ Reach body b := by
  generalize hs : Marked.lam binder body = src at h
  induction h generalizing body with
  | refl => exact ⟨body, hs.symm, .refl _⟩
  | @cons s u t p first _ ih =>
    cases hs
    cases p with
    | nil => simp [step, RepeatedSource.stepAt] at first
    | cons dir p =>
      cases dir <;> first | simp [step, RepeatedSource.stepAt] at first; done | skip
      rw [step_body, Option.map_eq_some_iff] at first
      obtain ⟨u, hu, rfl⟩ := first
      obtain ⟨b, ht, rest⟩ := ih rfl
      exact ⟨b, ht, .cons hu rest⟩

theorem project_under_binder
    (h : Reach (.lam binder (wrap outer inner head 0 left right)) target) :
    ∃ l r, target = .lam binder (wrap outer inner head 0 l r) ∧ Reach left l ∧ Reach right r := by
  obtain ⟨b, rfl, hbody⟩ := project_lam h
  obtain ⟨l, r, rfl, hl, hr⟩ := project hbody
  exact ⟨l, r, rfl, hl, hr⟩

open ReferenceExamples (omega dupTerm)

private theorem dup_stuck (h : Term.Beta dupTerm t) : False := by
  cases h with
  | body h =>
    cases h with
    | fn hv => cases hv
    | arg hv => cases hv

theorem omega_beta (h : Term.Beta omega t) : t = omega := by
  cases h with
  | contract => rfl
  | fn hf => exact (dup_stuck hf).elim
  | arg ha => exact (dup_stuck ha).elim

theorem omega_reduces (h : Term.Reduces omega t) : t = omega := by
  generalize hs : omega = src at h
  induction h with
  | refl => rfl
  | step hb _ ih =>
    have next := omega_beta (hs ▸ hb)
    exact (ih next.symm).trans (next.trans hs)

/-- At each ordinary reduct the right operand still erases to Ω, regardless
of how many marked steps the observer has witnessed on the left. -/
theorem no_normal_form (k : Nat) (left : Term) (nf : Term) :
    ¬ (Term.app (.app (.var k) left) omega).NormalFormOf nf := by
  rintro ⟨h, hn⟩
  let m : Mark := ⟨[], []⟩
  let l := FiniteSourceHistory.initial left
  let r := FiniteSourceHistory.initial omega
  have hl : l.erase = left := FiniteSourceHistory.initial_erase _
  have hr : r.erase = omega := FiniteSourceHistory.initial_erase _
  have he : (wrap m m m k l r).erase = .app (.app (.var k) left) omega := by
    simp [wrap, Marked.erase, hl, hr]
  obtain ⟨t, reach, rfl⟩ := FiniteSourceHistory.lift_reduces _ (he ▸ h)
  obtain ⟨l', r', rfl, _, hright⟩ := project reach
  have hw := omega_reduces (hr ▸ hright.erase)
  simp [wrap, Marked.erase, hw, Term.normal, Term.isLam, omega, dupTerm] at hn

theorem no_normal_form_under_binder (left nf : Term) :
    ¬ (Term.lam (.app (.app (.var 0) left) omega)).NormalFormOf nf := by
  rintro ⟨h, hn⟩
  let m : Mark := ⟨[], []⟩
  let b := FiniteSourceHistory.initial (.app (.app (.var 0) left) omega)
  have hb : b.erase = .app (.app (.var 0) left) omega := FiniteSourceHistory.initial_erase _
  have he : (Marked.lam m b).erase = .lam (.app (.app (.var 0) left) omega) := congrArg Term.lam hb
  obtain ⟨t, reach, rfl⟩ := FiniteSourceHistory.lift_reduces _ (he ▸ h)
  obtain ⟨b', rfl, hbody⟩ := project_lam reach
  exact no_normal_form 0 left b'.erase ⟨hb ▸ hbody.erase, hn⟩

end S8S10.PortOrigin.SourceHistoryContext
