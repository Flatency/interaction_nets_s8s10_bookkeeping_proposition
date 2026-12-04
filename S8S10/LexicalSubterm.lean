import S8S10.CompiledIdentityWindows
import S8S10.DynamicBinderPorts

namespace S8S10.PortOrigin.LexicalSubterm

open Source (Addr subtermAt binderAt)
open Development (Marked)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)

private theorem variable_index (h : binderAt t v = some b) :
    ∃ k, subtermAt t v = some (.var k) ∧ k < v.count .body := by
  change ∃ k, subtermAt t v = some (.var k) ∧ k < v.count .body + ([] : List Addr).length
  unfold binderAt at h
  generalize ([] : Addr) = here at h
  generalize ([] : List Addr) = env at h ⊢
  induction v generalizing t here env with
  | nil =>
    cases t with
    | var k => exact ⟨k,rfl,by simpa using (List.getElem?_eq_some_iff.mp h).choose⟩
    | app | lam => contradiction
  | cons e v ih =>
    cases t <;> cases e <;> try contradiction
    case lam.body body =>
      obtain ⟨k,leaf,bound⟩ := ih (t := body) (here ++ [Branch.body]) (here :: env) h
      exact ⟨k,leaf,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound⟩
    case app.fn f a =>
      obtain ⟨k,leaf,bound⟩ := ih (t := f) (here ++ [Branch.fn]) env h
      exact ⟨k,leaf,by simpa using bound⟩
    case app.arg f a =>
      obtain ⟨k,leaf,bound⟩ := ih (t := a) (here ++ [Branch.arg]) env h
      exact ⟨k,leaf,by simpa using bound⟩

private theorem enclosing (leaf : subtermAt t v = some (.var k)) (bound : k < v.count .body) :
    ∃ b s q, v = b ++ .body :: q ∧ subtermAt t b = some (.lam s) ∧ subtermAt s q = some (.var (q.count .body)) := by
  induction v generalizing t with
  | nil => simp at bound
  | cons e v ih =>
    cases t <;> cases e <;> try contradiction
    case lam.body body =>
      by_cases below : k < v.count .body
      · obtain ⟨b,s,q,eq,lam,use⟩ := ih (t := body) leaf below
        exact ⟨.body :: b,s,q,congrArg (Branch.body :: ·) eq,lam,use⟩
      · have index : k = v.count .body := by simp at bound; omega
        exact ⟨[],body,v,rfl,rfl,index ▸ leaf⟩
    case app.fn f a =>
      obtain ⟨b,s,q,eq,lam,use⟩ := ih (t := f) leaf (by simpa using bound)
      exact ⟨.fn :: b,s,q,congrArg (Branch.fn :: ·) eq,lam,use⟩
    case app.arg f a =>
      obtain ⟨b,s,q,eq,lam,use⟩ := ih (t := a) leaf (by simpa using bound)
      exact ⟨.arg :: b,s,q,congrArg (Branch.arg :: ·) eq,lam,use⟩

/-- A successful lookup singles out the enclosing lambda for which the
    variable's index is exactly the number of intervening lambda bodies. -/
theorem binder_iff : binderAt t v = some b ↔ ∃ s q, v = b ++ .body :: q ∧
    subtermAt t b = some (.lam s) ∧ subtermAt s q = some (.var (q.count .body)) := by
  constructor
  · intro h
    obtain ⟨_,leaf,bound⟩ := variable_index h
    obtain ⟨owner,s,q,rfl,lam,use⟩ := enclosing leaf bound
    cases Option.some.inj (h.symm.trans (Source.binderAt_of_body_index lam use))
    exact ⟨s,q,rfl,lam,use⟩
  · rintro ⟨s,q,rfl,lam,use⟩
    exact Source.binderAt_of_body_index lam use

private theorem descend (h : subtermAt t p = some s) (q : Addr) :
    subtermAt t (p ++ q) = subtermAt s q := by
  induction p generalizing t with
  | nil => cases t <;> cases h <;> rfl
  | cons e p ih => cases t <;> cases e <;> first | exact ih h | contradiction

/-- An internal binder is identified exactly in both directions. The
    subterm may be open and may occur below other binders. -/
theorem under_iff (h : subtermAt t p = some s) :
    binderAt t (p ++ v) = some (p ++ b) ↔ binderAt s v = some b := by
  simp [binder_iff,List.append_assoc,descend h]

private theorem body_prefix (part : subtermAt t (b ++ .body :: q) = some s) :
    ∃ body, subtermAt t b = some (.lam body) ∧ subtermAt body q = some s := by
  induction b generalizing t with
  | nil => cases t <;> first | exact ⟨_,rfl,part⟩ | contradiction
  | cons e b ih =>
    cases t <;> cases e <;> first | exact ih part | contradiction

/-- If the variable escapes the subterm, only the surrounding path can
    provide its owner. The residual index counts intervening outer lambdas. -/
theorem external_iff (part : subtermAt t p = some s) (leaf : subtermAt s v = some (.var k))
    (free : v.count .body ≤ k) : binderAt t (p ++ v) = some b ↔
    ∃ q, p = b ++ .body :: q ∧ q.count .body = k - v.count .body := by
  have outside (a : Addr) (localOwner : binderAt s v = some a) : False := by
    obtain ⟨j,atVar,lt⟩ := variable_index localOwner
    rw [leaf] at atVar
    cases atVar
    omega
  constructor
  · intro hit
    obtain ⟨body,tail,split,lam,atVar⟩ := binder_iff.mp hit
    rcases List.append_eq_append_iff.mp split with ⟨a,rfl,_⟩ | ⟨rest,eq,tailEq⟩
    · exact False.elim (outside a ((under_iff part).mp hit))
    · cases rest with
      | nil =>
        have same : p = b := by simpa using eq
        subst b
        exact False.elim (outside [] ((under_iff part).mp (by simpa using hit)))
      | cons edge q =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj tailEq
        have idx := (descend part v).trans leaf
        rw [split,descend lam] at idx
        change subtermAt body (q ++ v) = some (.var k) at idx
        have counts : (q ++ v).count .body = k := Term.var.inj (Option.some.inj (atVar.symm.trans idx))
        rw [List.count_append] at counts
        exact ⟨q,eq,by omega⟩
  · rintro ⟨q,rfl,index⟩
    obtain ⟨body,lam,atSub⟩ := body_prefix part
    have idx : (q ++ v).count .body = k := by rw [List.count_append]; omega
    apply binder_iff.mpr
    exact ⟨body,q ++ v,by simp,lam,idx ▸ ((descend atSub v).trans leaf)⟩

/-- Preserve the two specific marks and their connecting de Bruijn edge. -/
theorem marked_under (sub : subtree t p = some s) (bound : binderAt s.erase v = some b)
    (leaf : markAt s v = some x) (owner : markAt s b = some y) :
    binderAt t.erase (p ++ v) = some (p ++ b) ∧ markAt t (p ++ v) = some x ∧ markAt t (p ++ b) = some y := by
  have atSub : subtermAt t.erase p = some s.erase := by simp [CompiledIdentityWindows.erased_subtree,sub]
  exact ⟨(under_iff atSub).mpr bound,(DynamicBinderPorts.under sub v).trans leaf,(DynamicBinderPorts.under sub b).trans owner⟩

/-- Transport any bound occurrence in the argument of an actual source beta.
    The argument's own lexical lookup decides whether to rebase its owner at
    the new use or retain the enclosing owner from the pre-state. -/
theorem argument_owner_after (fire : FiniteSourceHistory.step s cut = some u)
    (redex : subtree s cut = some (.app m (.lam l body) arg))
    (use : subtermAt body.erase v = some (.var (v.count .body)))
    (before : binderAt s.erase (cut ++ .arg :: q) = some owner) :
    binderAt u.erase (cut ++ (v ++ q)) = some
      (match binderAt arg.erase q with
       | some b => cut ++ (v ++ b)
       | none => owner) := by
  cases localBind : binderAt arg.erase q with
  | some b =>
    obtain ⟨a,inside,rfl,lam,leaf⟩ := binder_iff.mp localBind
    have insideCopy := CopiedSourceBinder.binder_after body arg (owner := b) (inside := inside) ⟨a,lam,leaf⟩ use
    have born := RepeatedLocalHistory.subtree_after_step fire
    simp only [RepeatedLocalHistory.contractumAt,redex] at born
    have copy : subtermAt u.erase cut = some (Development.inst body arg).erase := by
      simp [CompiledIdentityWindows.erased_subtree,born]
    exact (under_iff copy).mpr (by simpa only [List.append_assoc] using insideCopy)
  | none =>
    have atCut : subtermAt s.erase cut = some (.app (.lam body.erase) arg.erase) := by
      simp [CompiledIdentityWindows.erased_subtree,redex,Development.Marked.erase]
    obtain ⟨k,atVar,_⟩ := variable_index before
    have leaf : subtermAt arg.erase q = some (.var k) := (descend atCut (.arg :: q)).symm.trans atVar
    have free : q.count .body ≤ k := by
      apply Nat.le_of_not_gt
      intro lt
      obtain ⟨b,a,p,rfl,lam,atLeaf⟩ := enclosing leaf lt
      rw [Source.binderAt_of_body_index lam atLeaf] at localBind
      contradiction
    obtain ⟨gap,split,idx⟩ := (external_iff atCut (v := .arg :: q) (k := k) leaf (by simpa using free)).mp before
    subst cut
    simp at idx
    have kEq : gap.count .body + q.count .body = k := by omega
    exact (CopiedSourceBinder.enclosing_event fire redex (kEq ▸ leaf) use).2

/-- Compare the owners of the same input occurrence at two substituted uses.
    An owner outside the argument stays shared across both copies. -/
theorem copy_owners_eq_iff (fire : FiniteSourceHistory.step s cut = some u)
    (redex : subtree s cut = some (.app m (.lam l body) arg))
    (left : subtermAt body.erase v = some (.var (v.count .body)))
    (right : subtermAt body.erase w = some (.var (w.count .body)))
    (before : binderAt s.erase (cut ++ .arg :: q) = some owner) :
    binderAt u.erase (cut ++ (v ++ q)) = binderAt u.erase (cut ++ (w ++ q)) ↔
      v = w ∨ binderAt arg.erase q = none := by
  rw [argument_owner_after fire redex left before,argument_owner_after fire redex right before]
  cases binderAt arg.erase q <;> simp

end S8S10.PortOrigin.LexicalSubterm
