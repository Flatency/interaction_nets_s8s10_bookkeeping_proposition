import S8S10.GroupedSocketDomain

namespace S8S10.PortOrigin.DisjointSocketBindings

open Source (Addr binderAt subtermAt)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open Development (Mark Marked)
open FiniteSourceHistory (run initial)
open VariablePortReference (owner)
open GroupedLambdaSockets (Sockets Shell unique)
open LambdaSocketRows (scope Hit)
open GroupedSocketDomain (Wire)

/-- Distinct non-nested source subtrees cannot share a bound variable.
    If both ports name the same lambda, the variable index counts the
    intervening lambdas. The ambient state may be any finite beta prefix. -/
theorem copy_iff (ran : run (initial t) xs = some s)
    (pos : subtree s p = some (.lam m b)) (neg : subtree s n = some (.lam k u))
    (leaf : subtree u q = some (.var x idx))
    (apart : p = n ∨ (¬ p <+: n) ∧ (¬ n <+: p)) :
    owner s x = some m ↔ p = n ∧ idx = q.count .body := by
  have posM : markAt s p = some m := by simpa using (DynamicBinderPorts.under pos []).trans (show markAt (.lam m b) [] = some m from rfl)
  have inner : markAt u q = some x := by simpa using (DynamicBinderPorts.under leaf []).trans (show markAt (.var x idx) [] = some x from rfl)
  have negM : markAt s (n ++ .body :: q) = some x :=
    (DynamicBinderPorts.under neg (.body :: q)).trans inner
  have point : owner s x = some m ↔ binderAt s.erase (n ++ .body :: q) = some p := by
    rw [VariablePortReference.owner_iff ran]
    constructor
    · rintro ⟨v,a,vx,am,edge⟩
      have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
      have atV := Option.some.inj ((SourceMarkWords.address_of_read free vx).symm.trans (SourceMarkWords.address_of_read free negM))
      have atP := Option.some.inj ((SourceMarkWords.address_of_read free am).symm.trans (SourceMarkWords.address_of_read free posM))
      simpa [atV,atP] using edge
    · intro edge; exact ⟨_,_,negM,posM,edge⟩
  rw [point]
  have obj : subtermAt s.erase n = some (.lam u.erase) := by simp [CompiledIdentityWindows.erased_subtree,neg,Marked.erase]
  have var_ : subtermAt u.erase q = some (.var idx) := by simp [CompiledIdentityWindows.erased_subtree,leaf,Marked.erase]
  constructor
  · intro edge
    obtain ⟨z,r,eq,lam,atLeaf⟩ := LexicalSubterm.binder_iff.mp edge
    have pp : p <+: n ++ .body :: q := ⟨_,eq.symm⟩
    have same : p = n := apart.elim id fun neither =>
      False.elim ((List.prefix_or_prefix_of_prefix pp (List.prefix_append n _)).elim neither.1 neither.2)
    subst p
    cases Option.some.inj (lam.symm.trans obj)
    cases List.cons.inj (List.append_cancel_left eq) |>.2
    exact ⟨rfl,Term.var.inj (Option.some.inj (var_.symm.trans atLeaf))⟩
  · rintro ⟨rfl,rfl⟩
    exact LexicalSubterm.binder_iff.mpr ⟨_,_,rfl,obj,var_⟩

def Separate (t : Term) (s : Marked) (k : Sockets) (i j : Bool) :=
  ∀ p ∈ k.positive.get i, ∀ pos : Shell, unique t s p [] = some pos →
    ∀ n ∈ k.negative.get j, ∀ neg : Shell, unique t s n (scope p n pos.1) = some neg →
      pos.1 = neg.1 ∨ (¬ pos.1 <+: neg.1) ∧ (¬ neg.1 <+: pos.1)

private theorem lambdaAt (found : unique t s ticket region = some sh) :
    subtree s sh.1 = some (.lam sh.2.1 sh.2.2) :=
  (GroupedSocketDomain.shell_iff.mp (by rw [GroupedSocketDomain.unique_iff.mp found]; exact .head _)).2.1

/-- The criterion uses current source addresses and de Bruijn indices only.
    It covers an arbitrary count of alternatives in either native arm. -/
theorem binding_iff (ran : run (initial t) xs = some s) (apart : Separate t s k i j) :
    GroupedSocketDomain.Wire t s k i j h ↔
    ∃ p ∈ k.positive.get i, ∃ pos : Shell, unique t s p [] = some pos ∧
      ∃ n ∈ k.negative.get j, ∃ neg : Shell, unique t s n (scope p n pos.1) = some neg ∧
        pos.1 = neg.1 ∧ h.binder = pos.2.1 ∧
        ∃ q, h.path = [Branch.body] ++ q ∧ subtree neg.2.2 q = some (.var h.varMark (q.count .body)) := by
  constructor
  · rintro ⟨p,pm,pos,pick,n,nm,neg,take,⟨q,idx,path,var_⟩,bind,edge⟩
    rw [bind] at edge
    obtain ⟨same,rfl⟩ := (copy_iff ran (lambdaAt pick) (lambdaAt take) var_ (apart p pm pos pick n nm neg take)).mp edge
    exact ⟨p,pm,pos,pick,n,nm,neg,take,same,bind,q,path,var_⟩
  · rintro ⟨p,pm,pos,pick,n,nm,neg,take,same,bind,q,path,var_⟩
    refine ⟨p,pm,pos,pick,n,nm,neg,take,⟨q,_,path,var_⟩,bind,?_⟩
    rw [bind]
    exact (copy_iff ran (lambdaAt pick) (lambdaAt take) var_ (Or.inl same)).mpr ⟨same,rfl⟩

end S8S10.PortOrigin.DisjointSocketBindings
