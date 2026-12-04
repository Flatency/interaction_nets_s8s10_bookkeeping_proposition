import S8S10.SourceSnapshotOrigins

namespace S8S10.PortOrigin.SourceEventOrigins

open Source (Addr subtermAt binderAt)
open Development (Marked Mark)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial Reach step)
open RepeatedLocalHistory (subtree)
open SourceMarkWords (origins code)

/-- Observe a current occurrence using positions in a specified older source state. -/
def read (before after_ : Marked) (path : Addr) : Option (List Addr) :=
  (markAt after_ path).bind (fun m => origins before (code m))

private theorem under (sub : subtree s cut = some part) (p : Addr) :
    markAt s (cut ++ p) = markAt part p := by
  induction cut generalizing s with
  | nil => obtain rfl : s = part := by simpa [subtree] using sub
           rfl
  | cons d cut ih => cases s <;> cases d <;> first | exact ih sub | cases sub

/-- The decoded parents of a copied node are the substituted variable and
    the occurrence in the actual argument of this contextual beta step. -/
theorem copied (before : Reach (initial t) s) (fire : step s cut = some u)
    (redex : subtree s cut = some (.app appMark (.lam lamMark b) a))
    (use : subtermAt b.erase v = some (.var (v.count .body)))
    (atUse : markAt b v = some x) (atObj : markAt a q = some y) :
    read s u (cut ++ (v ++ q)) = some [cut ++ (.fn :: .body :: v),cut ++ (.arg :: q)] := by
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt,redex] at born
  have useMark : markAt s (cut ++ (.fn :: .body :: v)) = some x :=
    (under redex _).trans atUse
  have objMark : markAt s (cut ++ (.arg :: q)) = some y := (under redex _).trans atObj
  rw [read,under (part := Development.inst b a) born,Development.mark_after_inst b a v q x use atUse,atObj]
  exact SourceMarkWords.inserted_origins before useMark objMark

/-- For a variable owned inside the copied argument, the decoded source
    parents identify its binder copy. Compare the use positions recovered
    by the two reads, even when the variable and binder marks differ. -/
theorem binding_iff (before : Reach (initial t) s) (fire : step s cut = some u)
    (redex : subtree s cut = some (.app appMark (.lam lamMark b) a))
    (owned : CopiedSourceBinder.Owns a.erase owner inside)
    (use₁ : subtermAt b.erase v = some (.var (v.count .body)))
    (use₂ : subtermAt b.erase w = some (.var (w.count .body)))
    (at₁ : markAt b v = some x₁) (at₂ : markAt b w = some x₂)
    (varMark : markAt a (owner ++ .body :: inside) = some y₁)
    (lamMark' : markAt a owner = some y₂) :
    let occurrence := cut ++ (v ++ (owner ++ .body :: inside))
    let binder := cut ++ (w ++ owner)
    (binderAt u.erase occurrence = some binder ↔
      (read s u occurrence).bind List.head? = (read s u binder).bind List.head?) ∧
    read s u occurrence = some [cut ++ (.fn :: .body :: v),cut ++ (.arg :: (owner ++ .body :: inside))] ∧
    read s u binder = some [cut ++ (.fn :: .body :: w),cut ++ (.arg :: owner)] := by
  dsimp only
  have lex := (CopiedSourceBinder.event fire redex owned use₁ use₂ at₁ at₂ varMark lamMark').1
  rw [copied before fire redex use₁ at₁ varMark,copied before fire redex use₂ at₂ lamMark']
  simpa [List.append_assoc] using lex

private theorem ancestor_kept (fire : step s (owner ++ .body :: gap) = some u)
    (old : markAt s owner = some m) : markAt u owner = some m := by
  induction owner generalizing s u with
  | nil =>
    cases s with
    | var => cases fire
    | app _ f _ => cases f <;> cases fire
    | lam l b =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ((FiniteSourceHistory.step_body ..).symm ▸ fire :
        (step b gap).map (.lam l) = some u)
      exact old
  | cons d ds ih =>
    cases s with
    | var => cases d <;> cases old
    | lam m b =>
      cases d <;> try contradiction
      rw [List.cons_append,FiniteSourceHistory.step_body,Option.map_eq_some_iff] at fire
      obtain ⟨_,hit,rfl⟩ := fire
      exact ih hit old
    | app m f a =>
      cases d with
      | body => cases old
      | fn =>
        rw [List.cons_append,FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at fire
        obtain ⟨_,hit,rfl⟩ := fire
        exact ih hit old
      | arg =>
        rw [List.cons_append,FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at fire
        obtain ⟨_,hit,rfl⟩ := fire
        exact ih hit old

/-- If the actual contains a variable free relative to it, copying changes
    the variable's parents while its enclosing lexical owner can survive
    untouched. This separates the inner-use and outer-binder coordinates. -/
theorem enclosing (before : Reach (initial t) s) {owner gap : Addr}
    (fire : step s (owner ++ .body :: gap) = some u)
    (redex : subtree s (owner ++ .body :: gap) = some (.app appMark (.lam lamMark b) a))
    (leaf : subtermAt a.erase q = some (.var (gap.count .body + q.count .body)))
    (use : subtermAt b.erase v = some (.var (v.count .body)))
    (atUse : markAt b v = some x) (atVar : markAt a q = some y) (atOwner : markAt s owner = some z) :
    let cut := owner ++ .body :: gap
    binderAt s.erase (cut ++ .arg :: q) = some owner ∧
    binderAt u.erase (cut ++ (v ++ q)) = some owner ∧
    read s u (cut ++ (v ++ q)) = some [cut ++ .fn :: .body :: v,cut ++ .arg :: q] ∧
    read s u owner = some [owner] := by
  obtain ⟨old,new⟩ := CopiedSourceBinder.enclosing_event fire redex leaf use
  refine ⟨old,new,copied before fire redex use atUse atVar,?_⟩
  rw [read,ancestor_kept fire atOwner]
  exact SourceMarkWords.unchanged before atOwner

end S8S10.PortOrigin.SourceEventOrigins
