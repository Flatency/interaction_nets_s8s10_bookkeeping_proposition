import S8S10.FixedReference
namespace S8S10.PortOrigin.SourceAllowedRuns
open Schedule (Trace Steps Unlabelled Terminal InfiniteRun MaximalRun)
/-- Compare labelled steps only along prefixes already reached on one side. -/
def AgreesFrom {S L : Type} (seed : S) (E D : S → L → S → Prop) : Prop :=
  ∀ {k r}, Steps (Unlabelled D) k seed r → ∀ {f s}, E r f s ↔ D r f s

variable {S L : Type} {seed : S} {E D : S → L → S → Prop}

theorem AgreesFrom.traces (same : AgreesFrom seed E D)
    (pre : Steps (Unlabelled D) k seed r) : Trace E fs r s ↔ Trace D fs r s := by
  constructor
  · intro run
    induction run generalizing k with
    | nil => exact .nil
    | cons edge _ rest =>
      have one := (same pre).mp edge
      exact .cons one (rest (pre.snoc ⟨_,one⟩))
  · intro run
    induction run generalizing k with
    | nil => exact .nil
    | cons edge _ rest => exact .cons ((same pre).mpr edge) (rest (pre.snoc ⟨_,edge⟩))

theorem AgreesFrom.prefixes (same : AgreesFrom seed E D) :
    Steps (Unlabelled E) k seed r ↔ Steps (Unlabelled D) k seed r := by
  constructor <;> intro path <;> obtain ⟨fs,run,rfl⟩ := path.labels
  · exact ((same.traces .nil).mp run).steps
  · exact ((same.traces .nil).mpr run).steps

private theorem maximal_of_local {P Q : S → S → Prop}
    (map : ∀ {k r s}, Steps P k seed r → P r s → Q r s)
    (halt : ∀ {k r}, Steps P k seed r → Terminal P r → Terminal Q r)
    (run : MaximalRun P seed outcome) : MaximalRun Q seed outcome := by
  cases run with
  | finite path stop =>
    have move {r s n k} (pre : Steps P k seed r) (tail : Steps P n r s) : Steps Q n r s := by
      induction tail generalizing k with
      | nil => exact .nil
      | cons one _ rest => exact .cons (map pre one) (rest (pre.snoc one))
    exact .finite (move .nil path) (halt path stop)
  | infinite path =>
    obtain ⟨states,start,edges⟩ := path
    have reached (i : Nat) : Steps P i seed (states i) := by
      induction i with
      | zero => rw [start]; exact .nil
      | succ i ih => exact ih.snoc (edges i)
    exact .infinite ⟨states,start,fun i => map (reached i) (edges i)⟩

/-- Equality includes infinite outcomes, exact finite costs, and the full
    terminal state. No fairness or strong normalization premise is needed. -/
theorem AgreesFrom.maximal (same : AgreesFrom seed E D) :
    MaximalRun (Unlabelled E) seed out ↔ MaximalRun (Unlabelled D) seed out := by
  have atState {k r s} (pre : Steps (Unlabelled D) k seed r) :
      Unlabelled E r s ↔ Unlabelled D r s := exists_congr fun _ => same pre
  exact ⟨maximal_of_local (fun pre => (atState (same.prefixes.mp pre)).mp)
      (fun pre stop _ next => stop _ ((atState (same.prefixes.mp pre)).mpr next)),
    maximal_of_local (fun pre => (atState pre).mpr)
      (fun pre stop _ next => stop _ ((atState pre).mp next))⟩

end S8S10.PortOrigin.SourceAllowedRuns
