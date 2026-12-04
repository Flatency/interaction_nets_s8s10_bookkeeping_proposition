import S8S10.MarkedScopeOrder

namespace S8S10.PortOrigin.SourceCopyOwner

open Source (Addr binderAt subtermAt)
open Development (Mark Marked)
open FiniteSourceHistory (Reach run step initial)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open VariablePortReference (owner)
open MarkedScopeOrder (path)

/-- A binder enclosing the use stays in the enclosing context.
    Otherwise the argument transports a fresh copy of the binder. -/
def copiedOwner (use binder : Mark) : Mark :=
  if path binder <+: path use then binder else Lineage.inserted use binder

private theorem above (fire : step s (a ++ d :: q) = some z) : markAt z a = markAt s a := by
  induction a generalizing s z with
  | nil =>
    cases s with
    | var => cases d <;> cases fire
    | lam m s =>
      cases d <;> try contradiction
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ fire)
      rfl
    | app m f t =>
      cases d with
      | body => cases f <;> cases fire
      | fn => obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ fire); rfl
      | arg => obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ fire); rfl
  | cons e a ih =>
    cases s with
    | var => cases e <;> cases fire
    | lam m s =>
      cases e <;> try contradiction
      rw [List.cons_append,FiniteSourceHistory.step_body,Option.map_eq_some_iff] at fire
      obtain ⟨u,h,rfl⟩ := fire; exact ih h
    | app m f t =>
      cases e with
      | body => cases f <;> cases fire
      | fn =>
        rw [List.cons_append,FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at fire
        obtain ⟨u,h,rfl⟩ := fire; exact ih h
      | arg =>
        rw [List.cons_append,FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at fire
        obtain ⟨u,h,rfl⟩ := fire; exact ih h

private theorem path_cases {a p q : Addr} (h : a <+: p ++ q) : a <+: p ∨ ∃ b, a = p ++ b ∧ b <+: q := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append p q) with l | ⟨b,rfl⟩
  · exact .inl l
  · exact .inr ⟨b,rfl,by simpa using h⟩

/-- The output is evaluated on the two marks. An arbitrary surrounding
    source context, internal binders, and captured variables all use the
    same rule. No binder at the output is supplied as a premise. -/
theorem at_beta (ran : run (initial t) ps = some s) (fire : step s cut = some u)
    (redex : subtree s cut = some (.app app (.lam lam body) arg))
    (use : subtermAt body.erase v = some (.var (v.count .body)))
    (atUse : markAt body v = some m) (atLeaf : markAt arg q = some x) (bound : owner s x = some b) :
    owner u (Lineage.inserted m x) = some (copiedOwner m b) := by
  let argRoot := cut ++ [.arg]
  have atArg : subtree s argRoot = some arg := by
    simp [argRoot,CompiledIdentityWindows.subtree_append,redex,subtree]
  have argSyntax : subtermAt s.erase argRoot = some arg.erase := by rw [CompiledIdentityWindows.erased_subtree,atArg]; rfl
  have oldLeaf : markAt s (cut ++ .arg :: q) = some x := (DynamicBinderPorts.under redex _).trans atLeaf
  have oldUse : markAt s (cut ++ .fn :: .body :: v) = some m := (DynamicBinderPorts.under redex _).trans atUse
  have reach := FiniteSourceHistory.reach_of_run ran
  have free := SourceMarkWords.preserves reach (SourceMarkWords.initial_free _)
  unfold owner at bound
  rw [SourceMarkWords.address_of_read free oldLeaf] at bound
  change (binderAt s.erase (cut ++ .arg :: q)).bind (markAt s) = some b at bound
  obtain ⟨a,lex,atB⟩ := Option.bind_eq_some_iff.mp bound
  have within := MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable reach) atB oldUse
  have output := VariablePortReference.owner_after_copy reach fire redex use atUse atLeaf lex
  cases inside : binderAt arg.erase q with
  | some j =>
    have global := (LexicalSubterm.under_iff argSyntax).mpr inside
    have eq : a = argRoot ++ j := Option.some.inj (lex.symm.trans (by simpa [argRoot] using global))
    subst a
    have outside : ¬ path b <+: path m := fun bad => by simpa [argRoot] using within.mp bad
    have inArg : markAt arg j = some b := (DynamicBinderPorts.under atArg _).symm.trans atB
    have born := RepeatedLocalHistory.subtree_after_step fire
    simp only [RepeatedLocalHistory.contractumAt,redex] at born
    rw [output,inside,copiedOwner,if_neg outside]
    rw [DynamicBinderPorts.under (b := Development.inst body arg) born,
      Development.mark_after_inst _ _ _ _ m use atUse,inArg]
    rfl
  | none =>
    obtain ⟨body',p,hv,atLam,_⟩ := LexicalSubterm.binder_iff.mp lex
    have encloses : a <+: cut ++ .arg :: q := ⟨.body :: p,hv.symm⟩
    have anc : a <+: cut := by
      rcases path_cases encloses with done_ | ⟨rest,rfl,pref⟩
      · exact done_
      · cases rest with
        | nil => simp
        | cons d ds =>
          cases d <;> simp at pref
          have bad := (LexicalSubterm.under_iff (v := q) (b := ds) argSyntax).mp (by simpa [argRoot] using lex)
          simp [inside] at bad
    have keep := within.mpr (anc.trans (List.prefix_append ..))
    have ne : a ≠ cut := by
      rintro rfl
      rw [CompiledIdentityWindows.erased_subtree,redex] at atLam
      cases atLam
    obtain ⟨tail,e⟩ := anc
    cases tail with
    | nil => simp_all
    | cons d ds =>
      have stays := above (a := a) (d := d) (q := ds) (e.symm ▸ fire)
      simpa [inside,copiedOwner,keep,stays,atB] using output

end S8S10.PortOrigin.SourceCopyOwner
