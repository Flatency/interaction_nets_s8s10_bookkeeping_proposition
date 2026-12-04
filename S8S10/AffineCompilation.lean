import S8S10.CompilerUseLocations
import S8S10.GroupedInitialFanDomain

namespace S8S10

/-- Each lambda binds at most one syntactic occurrence. The de Bruijn index
    tracked by `lexicalSites` increases under inner lambdas. Free variables
    are unrestricted. -/
def Term.Affine : Term → Prop
  | .var _ => True
  | .lam b => b.Affine ∧ (Compiler.lexicalSites 0 b).length ≤ 1
  | .app f a => f.Affine ∧ a.Affine

namespace Compiler

private def NoDupNeg (s : Builder) : Prop := ∀ n, (n,Tag.dupNeg) ∉ s.nodes

private theorem cell_clean (s : Builder) (tag : Tag) (safe : tag ≠ .dupNeg) (p q : Endpoint) :
    NoDupNeg ((s.cell tag).link p q) ↔ NoDupNeg s := by
  simp [NoDupNeg,Builder.cell,Builder.link,Ne.symm safe]

private theorem bindAux_clean (fuel : Nat) (s : Builder) (p : Endpoint)
    (xs : List Endpoint) (fits : xs.length ≤ fuel) :
    NoDupNeg (bindTreeAux fuel s p xs fits) ↔ NoDupNeg s ∧ xs.length ≤ 1 := by
  induction fuel generalizing s p xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    simpa [bindTreeAux] using cell_clean s .eraNeg (by decide) p (.port s.next 0)
  | succ fuel ih =>
    cases xs with
    | nil => simpa [bindTreeAux] using cell_clean s .eraNeg (by decide) p (.port s.next 0)
    | cons a tail =>
      cases tail with
      | nil => simp [bindTreeAux,NoDupNeg,Builder.link]
      | cons b rest =>
        have fork : ¬ NoDupNeg ((s.cell .dupNeg).link p (.port s.next 0)) := by
          intro h
          exact h s.next (List.mem_cons_self ..)
        simp [bindTreeAux,ih,fork]

private theorem binderSinks_length (A : Placement) (b : Term) (path : List Branch)
    (sink : Endpoint) (s : Builder) :
    (binderSinks (emit A path sink s b).2).length = (lexicalSites 0 b).length := by
  rw [← binder_locations b A path sink s, ← location_paths b A path sink s 0]
  simp

private theorem emit_clean_iff (A : Placement) (t : Term) (path : List Branch)
    (sink : Endpoint) (s : Builder) :
    NoDupNeg (emit A path sink s t).1 ↔ NoDupNeg s ∧ t.Affine := by
  induction t generalizing path sink s with
  | var => simp [emit,Term.Affine]
  | lam b ih =>
    simp only [emit,bindTree,bindAux_clean,ih,binderSinks_length,Term.Affine,
      cell_clean _ .lam (by decide),and_assoc]
  | app f a hf ha =>
    have safe : (if A path then Tag.app else .lapp) ≠ .dupNeg := by split <;> decide
    simp only [emit,ha,hf,cell_clean _ _ safe,Term.Affine,and_assoc]

end Compiler

/-- For any APP/LAPP placement, a negative fan occurs exactly when a source
    binder has more than one use. This also holds for open terms. -/
theorem Term.affine_iff_compileRoot_no_dupNeg (A : Placement) (t : Term) :
    t.Affine ↔ ∀ n, (n,.dupNeg) ∉ (compileRoot A t).nodes := by
  simp only [compileRoot,rootFragment,List.mem_reverse]
  change t.Affine ↔ Compiler.NoDupNeg (Compiler.emit A [] (.port 0 0) _ t).1
  rw [Compiler.emit_clean_iff]
  simp [Compiler.NoDupNeg]

theorem Term.Affine.compileRoot_no_dupNeg (h : t.Affine) (A : Placement) (n : Nat) :
    (n,.dupNeg) ∉ (compileRoot A t).nodes :=
  (Term.affine_iff_compileRoot_no_dupNeg A t).mp h n

theorem Term.Affine.compileRoot_no_fans (h : t.Affine) (A : Placement) (n : Nat) :
    (n,.dupNeg) ∉ (compileRoot A t).nodes ∧ (n,.dupPos) ∉ (compileRoot A t).nodes :=
  ⟨h.compileRoot_no_dupNeg A n, PortOrigin.GroupedInitialFanDomain.compile_no_dupPos A t n⟩

end S8S10
