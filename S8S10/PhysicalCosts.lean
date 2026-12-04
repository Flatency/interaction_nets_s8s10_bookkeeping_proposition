import S8S10.ContractSquare

namespace S8S10.Schedule

universe u v
variable {S : Type u} {L : Type v} {E : S → L → S → Prop}

/-- Independent firings keep their own labels on the opposite edges. -/
def LabelDiamond (E : S → L → S → Prop) : Prop :=
  ∀ {s x y a b}, E s a x → E s b y → (x = y ∧ a = b) ∨ ∃ z, E x b z ∧ E y a z

theorem LabelDiamond.strip (diamond : LabelDiamond E) (run : Trace E xs s t)
    (halt : Terminal (Unlabelled E) t) (first : E s c u) :
    ∃ ys, Trace E ys u t ∧ xs.Perm (c :: ys) := by
  induction run generalizing c u with
  | nil => exact False.elim (halt _ ⟨_,first⟩)
  | cons edge _ ih =>
    rcases diamond edge first with ⟨rfl,rfl⟩ | ⟨z,next,across⟩
    · exact ⟨_,‹Trace E _ _ _›,.refl _⟩
    · obtain ⟨_,tail,labels⟩ := ih halt next
      exact ⟨_,.cons across tail,(List.Perm.cons _ labels).trans (.swap ..)⟩

theorem LabelDiamond.completePrefix (diamond : LabelDiamond E) (run : Trace E xs s t)
    (halt : Terminal (Unlabelled E) t) (pre : Trace E ys s u) :
    ∃ rest, Trace E rest u t ∧ xs.Perm (ys ++ rest) := by
  induction pre generalizing xs with
  | nil => exact ⟨_,run,.refl _⟩
  | cons step _ ih =>
    obtain ⟨_,afterStep,perm⟩ := diamond.strip run halt step
    obtain ⟨_,tail,labels⟩ := ih afterStep
    exact ⟨_,tail,perm.trans (.cons _ labels)⟩

theorem LabelDiamond.agrees (diamond : LabelDiamond E) (left : Trace E xs s t)
    (right : Trace E ys s u) (halt : Terminal (Unlabelled E) t)
    (stop : Terminal (Unlabelled E) u) : t = u ∧ xs.Perm ys := by
  obtain ⟨_,rest,labels⟩ := diamond.completePrefix left halt right
  cases rest with
  | nil => exact ⟨rfl,by simpa using labels⟩
  | cons edge _ => exact False.elim (stop _ ⟨_,edge⟩)

end S8S10.Schedule

namespace S8S10.PhysicalSquare

/-- These are the actual commits and manager allocations of the machine
    rule table, including costs in subnets that never reach the root. -/
theorem labelDiamond (B : Implementation R M) : Schedule.LabelDiamond (LiveFire B) :=
  fun left right => charged (ContractSquare.commutes _ _) left right

theorem live_diamond (B : Implementation R M) : Schedule.Diamond (RunStep B) :=
  diamond (ContractSquare.commutes _ _)

private theorem sum_perm {xs ys : List Nat} (eq : xs.Perm ys) : xs.sum = ys.sum := by
  induction eq with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jk => exact ih.trans jk

theorem same_cost {B : Implementation R M} {s t u : Live B} {xs ys : List Charge}
    (left : Schedule.Trace (LiveFire B) xs s t)
    (right : Schedule.Trace (LiveFire B) ys s u)
    (halt : Schedule.Terminal (RunStep B) t) (stop : Schedule.Terminal (RunStep B) u)
    (initialManagers : Nat) :
    t = u ∧ xs.Perm ys ∧ Cost.work initialManagers xs = Cost.work initialManagers ys := by
  obtain ⟨same,perm⟩ := Schedule.LabelDiamond.agrees (E := LiveFire B) (labelDiamond B) left right halt stop
  exact ⟨same,perm,by simp only [Cost.work,perm.length_eq,sum_perm (perm.map Charge.managers)]⟩

/-- One finite whole-net halt fixes the endpoint and length of every
    maximal schedule, without requiring fair scheduling or source NF. -/
theorem maximal {B : Implementation R M} {s t : Live B} {out : Option (Nat × Live B)}
    (known : Schedule.Steps (RunStep B) k s t)
    (stop : Schedule.Terminal (RunStep B) t) (anyRun : Schedule.MaximalRun (RunStep B) s out) :
    out = some (k,t) := Schedule.maximalOutcome (live_diamond B) known stop anyRun

end S8S10.PhysicalSquare
