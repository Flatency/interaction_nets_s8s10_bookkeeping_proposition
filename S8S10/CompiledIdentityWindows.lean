import S8S10.CompiledForkBeta

namespace S8S10.PortOrigin.CompiledIdentityWindows

open Compiler.CompiledForks (Origin rootLookup)
open Source (Addr subtermAt)
open Development (Mark Marked inst)
open FiniteSourceHistory (initial step)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open CompiledForkBeta (stamp stamp_erase initial_subtree mark_stamp)

def identityCopy (object use : Addr) : Marked :=
  .lam ⟨object,[use]⟩ (.var ⟨object ++ [.body],[use]⟩ 0)

theorem subtree_append (s : Marked) (p q : Addr) :
    subtree s (p ++ q) = (subtree s p).bind (fun t => subtree t q) := by
  induction p generalizing s with
  | nil => simp [subtree]
  | cons d p ih => cases s <;> cases d <;> first | rfl | exact ih _

theorem erased_subtree (s : Marked) (p : Addr) :
    subtermAt s.erase p = (subtree s p).map Marked.erase := by
  induction p generalizing s with
  | nil => simp [subtree,subtermAt]
  | cons d p ih => cases s <;> cases d <;> first | rfl | exact ih _

private theorem read_at (s : Marked) (p q : Addr) (found : subtree s p = some v) :
    markAt s (p ++ q) = markAt v q := by
  induction p generalizing s with
  | nil =>
    obtain rfl : s = v := by simpa [subtree] using found
    rfl
  | cons d p ih => cases s <;> cases d <;> first | exact ih _ found | cases found

/-- A binder crossed on the way to a use lifts the substitution. The closed
    identity survives these shifts with its bound variable still at index zero. -/
private theorem subst_identity (b : Term) (σ : Nat → Term) (i : Nat)
    (image : σ i = .lam (.var 0)) (p : Addr)
    (used : subtermAt b p = some (.var (i + p.count .body))) :
    subtermAt (b.substitute σ) p = some (.lam (.var 0)) := by
  induction p generalizing b σ i with
  | nil =>
    obtain rfl : b = .var i := by simpa [subtermAt] using used
    simpa [subtermAt,Term.substitute] using image
  | cons d p ih =>
    cases b with
    | var => cases d <;> cases used
    | lam b =>
      cases d with
      | fn | arg => cases used
      | body =>
        apply ih b (Term.liftSubst σ) (i+1)
        · simp [Term.liftSubst,image,Term.rename,Term.liftRename]
        · simpa [subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using used
    | app f a => cases d <;> first | exact ih _ σ i image (by simpa [subtermAt] using used) | cases used

private theorem identity_at_use (body : Term) (base object p : Addr)
    (used : subtermAt body p = some (.var (p.count .body))) :
    subtree (inst (stamp base body) (stamp object (.lam (.var 0)))) p =
      some (identityCopy object (base ++ p)) := by
  let b := stamp base body
  let a := stamp object (.lam (.var 0))
  have index : subtermAt b.erase p = some (.var (p.count .body)) := by simpa [b,stamp_erase] using used
  have mark := mark_stamp body base p used
  have marks := Development.mark_after_inst b a p
  have er : subtermAt (inst b a).erase p = some (.lam (.var 0)) := by
    rw [Development.erase_inst,stamp_erase,stamp_erase,Term.instantiate]
    apply subst_identity _ _ 0 rfl
    simpa using used
  rw [erased_subtree] at er
  obtain ⟨v,hv,shape⟩ := Option.map_eq_some_iff.mp er
  have top := marks [] _ index mark
  have leaf := marks [.body] _ index mark
  rw [read_at _ _ _ hv] at top leaf
  change markAt v [] = some ⟨object,[base ++ p]⟩ at top
  change markAt v [.body] = some ⟨object ++ [.body],[base ++ p]⟩ at leaf
  change subtree (inst b a) p = _
  rw [hv]
  cases v with
  | var | app => cases shape
  | lam r v =>
    cases v with
    | lam | app => cases shape
    | var l k =>
      cases shape
      cases top
      cases leaf
      rfl

/-- After the actual source beta, read the full marked identity that each
    branch use received. The copy address is the absolute original variable
    occurrence, while both marks retain the original argument addresses. -/
theorem initial_fork_identity {A : Placement} {src : Term} {id : Nat} {d : Origin} {cut : Addr}
    (fork : rootLookup A src id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt src cut = some (.app (.lam d.body) (.lam (.var 0)))) :
    ∃ u, step (initial src) cut = some u ∧ ∀ (side : Bool) (site : Addr × Endpoint),
      site ∈ (if side then d.right else d.left).uses →
      subtree u (cut ++ site.1) = some (identityCopy (cut ++ [.arg]) (d.owner ++ .body :: site.1)) := by
  have live := (Compiler.CompiledForks.rootLookup_domain A src id).mp
    (Option.isSome_iff_exists.mpr ⟨d,fork⟩)
  obtain ⟨d',hit,valid⟩ := Compiler.CompiledForks.compileRoot_fork A src id live
  cases Option.some.inj (hit.symm.trans fork)
  obtain ⟨_,u,_,fired,_⟩ := CompiledForkBeta.initial_fork_copy (inner := []) fork owner redex
    (show subtermAt (.lam (.var 0)) [] = some (.lam (.var 0)) by rfl)
  have before := initial_subtree src cut
  rw [redex] at before
  have here := RepeatedLocalHistory.subtree_after_step fired
  simp only [RepeatedLocalHistory.contractumAt,before,Option.map_some,stamp] at here
  refine ⟨u,fired,?_⟩
  intro side site member
  have used : subtermAt d.body site.1 = some (.var (site.1.count .body)) := by
    apply valid.bound
    apply List.mem_map.mpr
    refine ⟨site,?_,rfl⟩
    cases side
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  rw [subtree_append,here]
  have address : d.owner ++ .body :: site.1 = ((cut ++ [.fn]) ++ [.body]) ++ site.1 := by
    rw [owner]
    exact (List.append_assoc (cut ++ [.fn]) [.body] site.1).symm
  rw [address]
  exact identity_at_use d.body ((cut ++ [.fn]) ++ [.body]) (cut ++ [.arg]) site.1 used

end S8S10.PortOrigin.CompiledIdentityWindows
