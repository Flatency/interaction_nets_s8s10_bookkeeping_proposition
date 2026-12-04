import S8S10.IdentityOperandMarks
import S8S10.SourceSnapshotOrigins

namespace S8S10.PortOrigin.SourceMarkSubstitution

open Source (Addr)
open Development (Mark Marked Image liftImage)
open IdentityOperandMarks (mapMarks)
open FiniteSourceHistory (run step)
open SourceMarkWords (code)

/-- Interpret each source atom as a full occurrence word. In particular,
    each intermediate use contributes its own (possibly nonempty) history. -/
def expand (env : Addr → Mark) (m : Mark) : Mark :=
  {env m.origin with copies := m.copies.flatMap (code ∘ env) ++ (env m.origin).copies}

theorem word (env : Addr → Mark) (m : Mark) : code (expand env m) = (code m).flatMap (code ∘ env) := by
  simp [code,expand,List.flatMap_append,List.append_assoc]

theorem inserted (env : Addr → Mark) (use obj : Mark) :
    expand env (Lineage.inserted use obj) = Lineage.inserted (expand env use) (expand env obj) := by
  simp [expand,Lineage.inserted,code,List.flatMap_append,List.append_assoc]

abbrev lift (env : Addr → Mark) := mapMarks (expand env)

theorem erase (env : Addr → Mark) (s : Marked) : (lift env s).erase = s.erase := by
  induction s <;> simp_all [lift,mapMarks,Marked.erase]

theorem at_path (f : Mark → Mark) (s : Marked) (p : Addr) :
    RepeatedSource.markAt (mapMarks f s) p = (RepeatedSource.markAt s p).map f := by
  induction p generalizing s with
  | nil => cases s <;> rfl
  | cons d p ih => cases s <;> cases d <;> first | rfl | exact ih _

private theorem push (env : Addr → Mark) (s : Marked) (xs : List Addr) :
    lift env (s.push xs) = (lift env s).push (xs.flatMap (code ∘ env)) := by
  have same (m : Mark) : expand env ⟨m.origin,xs ++ m.copies⟩ =
      ⟨(expand env m).origin,xs.flatMap (code ∘ env) ++ (expand env m).copies⟩ := by
    simp [expand,List.flatMap_append,List.append_assoc]
  induction s with
  | var => exact congrArg (Marked.var · _) (same _)
  | lam m b ih =>
    change Marked.lam _ _ = Marked.lam _ _
    exact congr (congrArg Marked.lam (same m)) ih
  | app m f a hf ha =>
    change Marked.app _ _ _ = Marked.app _ _ _
    exact congr (congr (congrArg Marked.app (same m)) hf) ha

private theorem rename (env : Addr → Mark) (s : Marked) (ρ : Nat → Nat) :
    lift env (s.rename ρ) = (lift env s).rename ρ := by
  induction s generalizing ρ <;> simp_all [lift,mapMarks,Marked.rename]

private theorem subst (env : Addr → Mark) (s : Marked) (σ τ : Nat → Image)
    (images : ∀ k, τ k = (match σ k with | .index j => .index j | .actual a => .actual (lift env a))) :
    lift env (s.subst σ) = (lift env s).subst τ := by
  induction s generalizing σ τ with
  | var m k =>
    cases h : σ k with
    | index => simp [lift,mapMarks,Marked.subst,images,h]
    | actual a =>
      change lift env (match σ k with | .index j => .var m j | .actual obj => obj.push (code m)) = _
      simpa only [h,push,← word] using
        (show (lift env a).push (code (expand env m)) = (lift env (.var m k)).subst (τ) by
          simp [lift,mapMarks,Marked.subst,images,h,code])
  | lam m b ih =>
    apply congrArg (Marked.lam (expand env m)) (ih (liftImage σ) (liftImage τ) ?_)
    intro k
    cases k with
    | zero => rfl
    | succ k => cases h : σ k <;> simp [liftImage,images,h,rename]
  | app m f a hf ha =>
    change Marked.app _ _ _ = Marked.app _ _ _
    exact congr (congrArg (Marked.app (expand env m)) (hf σ τ images)) (ha σ τ images)

theorem step_eq (env : Addr → Mark) (s : Marked) (p : Addr) :
    step (lift env s) p = (step s p).map (lift env) := by
  induction p generalizing s with
  | nil =>
    cases s with
    | var | lam => rfl
    | app _ f a =>
      cases f with
      | var | app => rfl
      | lam _ b =>
        exact congrArg some (subst env b _ _ (fun k => by cases k <;> rfl)).symm
  | cons d p ih =>
    cases s with
    | var => cases d <;> rfl
    | lam m b =>
      cases d <;> try rfl
      change step (.lam (expand env m) (lift env b)) (.body :: p) = _
      rw [FiniteSourceHistory.step_body,FiniteSourceHistory.step_body,ih]
      cases step b p <;> rfl
    | app m f a =>
      cases d with
      | body => cases f <;> rfl
      | fn =>
        change step (.app (expand env m) (lift env f) (lift env a)) (.fn :: p) = _
        rw [FiniteSourceHistory.step_fn,FiniteSourceHistory.step_fn,ih]
        cases step f p <;> rfl
      | arg =>
        change step (.app (expand env m) (lift env f) (lift env a)) (.arg :: p) = _
        rw [FiniteSourceHistory.step_arg,FiniteSourceHistory.step_arg,ih]
        cases step a p <;> rfl

theorem run_eq (env : Addr → Mark) (s : Marked) (ps : List Addr) :
    run (lift env s) ps = (run s ps).map (lift env) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [run,run,step_eq]; cases step s p <;> first | rfl | exact ih _

end S8S10.PortOrigin.SourceMarkSubstitution
