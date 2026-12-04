import S8S10.GroupedSocketDomain
import S8S10.SourceMarkExpansion

namespace S8S10.PortOrigin.SourceWordLength

open Development (Marked Mark Image)
open Source (Addr)
open SourceMarkWords (code words)
open FiniteSourceHistory (initial run step)

def Cap (n : Nat) (s : Marked) := ∀ w ∈ words s, w.length ≤ n
private theorem mono (h : Cap n s) (le : n ≤ k) : Cap k s := fun w m => Nat.le_trans (h w m) le
private theorem var_ : Cap n (.var m i) ↔ (code m).length ≤ n := by simp [Cap,words]
private theorem lam : Cap n (.lam m b) ↔ (code m).length ≤ n ∧ Cap n b := by simp [Cap,words]
private theorem app : Cap n (.app m f a) ↔ (code m).length ≤ n ∧ Cap n f ∧ Cap n a := by
  simp [Cap,words,List.mem_append,or_imp,forall_and]
private theorem rename (h : Cap n s) : Cap n (s.rename ρ) := by simpa [Cap,SourceMarkWords.words_rename] using h

private theorem subst (body : Cap n s) (images : ∀ k a, σ k = .actual a → Cap m a) : Cap (n+m) (s.subst σ) := by
  induction s generalizing σ with
  | var x k =>
    have size := var_.mp body
    cases eq : σ k with
    | index i => simpa [Marked.subst,eq,var_] using (show (code x).length ≤ n+m by omega)
    | actual a =>
      intro w mem
      simp only [Marked.subst,eq,SourceMarkWords.words_push,List.mem_map] at mem
      obtain ⟨v,bel,rfl⟩ := mem
      exact List.length_append .. ▸ Nat.add_le_add size (images k a eq v bel)
  | lam x s ih =>
    apply lam.mpr
    refine ⟨Nat.le_trans (lam.mp body).1 (by omega),ih (lam.mp body).2 ?_⟩
    intro k a eq
    cases k with
    | zero => contradiction
    | succ k => cases h : σ k with
      | index => simp [Development.liftImage,h] at eq
      | actual b => cases (by simpa [Development.liftImage,h] using eq : b.rename Nat.succ = a); exact rename (images k b h)
  | app x f a ih ij => exact app.mpr ⟨Nat.le_trans (app.mp body).1 (by omega),ih (app.mp body).2.1 images,ij (app.mp body).2.2 images⟩

theorem one (fire : step s p = some u) (cap : Cap n s) : Cap (n+n) u := by
  induction p generalizing s u with
  | nil =>
    cases s with
    | var | lam => cases fire
    | app x f a => cases f with
      | var | app => cases fire
      | lam y b =>
        cases Option.some.inj fire
        apply subst (lam.mp (app.mp cap).2.1).2
        intro i t e; cases i <;> cases e
        exact (app.mp cap).2.2
  | cons d p ih =>
    cases s with
    | var => cases d <;> cases fire
    | lam m b => cases d with
      | body =>
        obtain ⟨_,cut,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ fire)
        exact lam.mpr ⟨Nat.le_trans (lam.mp cap).1 (by omega),ih cut (lam.mp cap).2⟩
      | arg | fn => cases fire
    | app m f a => cases d with
      | body => cases f <;> cases fire
      | fn =>
        obtain ⟨_,cut,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ fire)
        exact app.mpr ⟨Nat.le_trans (app.mp cap).1 (by omega),ih cut (app.mp cap).2.1,mono (app.mp cap).2.2 (by omega)⟩
      | arg =>
        obtain ⟨_,cut,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ fire)
        exact app.mpr ⟨Nat.le_trans (app.mp cap).1 (by omega),mono (app.mp cap).2.1 (by omega),ih cut (app.mp cap).2.2⟩

theorem start (t : Term) : Cap 1 (initial t) := by
  have stamp (b : Addr) (s : Term) : Cap 1 (CompiledForkBeta.stamp b s) := by
    induction s generalizing b with
    | var => exact var_.mpr (by simp [code])
    | lam _ ih => exact lam.mpr ⟨by simp [code],ih _⟩
    | app _ _ ih ij => exact app.mpr ⟨by simp [code],ih _,ij _⟩
  have eq := CompiledForkBeta.initial_subtree t []
  have e : initial t = CompiledForkBeta.stamp [] t := by simpa [RepeatedLocalHistory.subtree,Source.subtermAt] using eq
  rw [e]; exact stamp _ _

end S8S10.PortOrigin.SourceWordLength
