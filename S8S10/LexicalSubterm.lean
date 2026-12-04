import S8S10.LexicalSubtermCore
import S8S10.CompiledIdentityWindows
import S8S10.DynamicBinderPorts

namespace S8S10.PortOrigin.LexicalSubterm

open Source (Addr subtermAt binderAt)
open Development (Marked)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)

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
