import S8S10.NativeCoverageTree

namespace S8S10.PortOrigin.NativeUniformBudget

open SourcePrefixReplay (Lookup)
open NativeCoverageTree (Bounded Covered next next_fire check agrees)
open HistoryOracle (LiveFan)
open Schedule (Steps)
open Trace (Move)

/-- Raising the source budget retains every successful lookup. -/
def Monotone (q : Nat → Lookup) : Prop :=
  ∀ {a b r p n v}, a ≤ b → q a r p n = some v → q b r p n = some v

def Pointwise (q : Nat → Lookup) (o : Oracle) (r : RefState) : Prop :=
  ∀ {k u p n}, Steps (RefStep o) k r u → LiveFan u p n → ∃ b, q b u p n = some (o u p n)

def PrefixPointwise (q : Nat → Lookup) (o : Oracle) (horizon : Nat) (r : RefState) : Prop :=
  ∀ {k u p n}, k < horizon → Steps (RefStep o) k r u → LiveFan u p n →
    ∃ b, q b u p n = some (o u p n)

/-- Check all live fans at distances strictly below the horizon. Depth zero
    succeeds immediately, even when the native state has enabled moves. -/
def checkPrefix (q : Lookup) (o : Oracle) : Nat → RefState → Bool
  | 0, _ => true
  | h+1, r => (First.moves r.net).all fun m => agrees q o r m && checkPrefix q o h (next o r m)

theorem checkPrefix_succ : checkPrefix q o (h+1) r = true ↔
    (∀ p n, LiveFan r p n → q r p n = some (o r p n)) ∧
    ∀ u, RefStep o r u → checkPrefix q o h u = true := by
  constructor
  · intro success
    have all := List.all_eq_true.mp success
    constructor
    · intro p n live
      have ok := (Bool.and_eq_true_iff.mp (all ⟨p,n,.dupPos,.dupNeg⟩ ((First.mem_moves ..).mpr live))).1
      simpa [agrees] using ok
    · intro u step
      obtain ⟨m,hm,rfl⟩ := NativeCoverageTree.step_iff.mp step
      exact (Bool.and_eq_true_iff.mp (all m hm)).2
  · rintro ⟨here,children⟩
    apply List.all_eq_true.mpr
    intro m hm
    refine Bool.and_eq_true_iff.mpr ⟨?_,children _ ⟨_,next_fire hm⟩⟩
    unfold agrees
    split
    · next h =>
      apply beq_iff_eq.mpr
      apply here
      simpa [h.1,h.2] using (First.mem_moves ..).mp hm
    · rfl

theorem checkPrefix_iff : checkPrefix q o horizon r = true ↔
    ∀ {k u p n}, k < horizon → Steps (RefStep o) k r u → LiveFan u p n →
      q u p n = some (o u p n) := by
  induction horizon generalizing r with
  | zero =>
    constructor
    · intro _ k u p n len
      exact (Nat.not_lt_zero k len).elim
    · intro _
      rfl
  | succ h ih =>
    rw [checkPrefix_succ]
    constructor
    · rintro ⟨here,children⟩ k u p n len path live
      cases path with
      | nil => exact here _ _ live
      | cons edge tail => exact (ih.mp (children _ edge)) (Nat.lt_of_succ_lt_succ len) tail live
    · intro ok
      exact ⟨fun _ _ live => ok (Nat.zero_lt_succ _) .nil live,
        fun _ edge => ih.mpr (fun len tail live => ok (Nat.succ_lt_succ len) (.cons edge tail) live)⟩

theorem checkPrefix_mono (mono : Monotone q) (le : a ≤ b)
    (ok : checkPrefix (q a) o h r = true) : checkPrefix (q b) o h r = true :=
  checkPrefix_iff.mpr (fun len path live => mono le (checkPrefix_iff.mp ok len path live))

theorem check_mono (mono : Monotone q) (le : a ≤ b) (ok : check (q a) o h r = true) :
    check (q b) o h r = true := by
  obtain ⟨bound,sites⟩ := NativeCoverageTree.check_iff.mp ok
  exact NativeCoverageTree.check_iff.mpr ⟨bound,fun path live => mono le (sites path live)⟩

theorem finite_budget (xs : List α) (accepts : α → Nat → Prop)
    (raise : ∀ x {a b}, a ≤ b → accepts x a → accepts x b)
    (each : ∀ x ∈ xs, ∃ b, accepts x b) : ∃ b, ∀ x ∈ xs, accepts x b := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,head⟩ := each x (.head _)
    obtain ⟨b,tail⟩ := ih (fun y h => each y (.tail _ h))
    refine ⟨max a b,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | later
    · exact raise _ (Nat.le_max_left ..) head
    · exact raise _ (Nat.le_max_right ..) (tail y later)

/-- Finite branching gives a common budget for each fixed horizon, with no
    bound on the lengths of native executions or source continuations. -/
theorem prefix_uniform_iff (mono : Monotone q) :
    (∃ b, checkPrefix (q b) o h r = true) ↔ PrefixPointwise q o h r := by
  constructor
  · rintro ⟨b,ok⟩ k u p n len path live
    exact ⟨b,checkPrefix_iff.mp ok len path live⟩
  · intro sites
    induction h generalizing r with
    | zero => exact ⟨0,rfl⟩
    | succ h ih =>
      let accepts (m : Move) (b : Nat) :=
        (LiveFan r m.i m.j → q b r m.i m.j = some (o r m.i m.j)) ∧
        checkPrefix (q b) o h (next o r m) = true
      have each (m : Move) (hm : m ∈ First.moves r.net) : ∃ b, accepts m b := by
        have edge : RefStep o r (next o r m) := ⟨_,next_fire hm⟩
        obtain ⟨a,child⟩ := ih (r := next o r m)
          (fun len path live => sites (Nat.succ_lt_succ len) (.cons edge path) live)
        by_cases live : LiveFan r m.i m.j
        · obtain ⟨b,here⟩ := sites (Nat.zero_lt_succ _) .nil live
          exact ⟨max a b,fun _ => mono (Nat.le_max_right ..) here,
            checkPrefix_mono mono (Nat.le_max_left ..) child⟩
        · exact ⟨a,fun h => (live h).elim,child⟩
      obtain ⟨b,all⟩ := finite_budget (First.moves r.net) accepts
        (fun _ _ _ le ok => ⟨fun live => mono le (ok.1 live),checkPrefix_mono mono le ok.2⟩) each
      refine ⟨b,checkPrefix_succ.mpr ⟨?_,?_⟩⟩
      · intro p n live
        exact (all ⟨p,n,.dupPos,.dupNeg⟩ ((First.mem_moves ..).mpr live)).1 live
      · intro u step
        obtain ⟨m,hm,rfl⟩ := NativeCoverageTree.step_iff.mp step
        exact (all m hm).2

/-- At the endpoint of a longest native path there cannot be a live fan:
    firing it would extend that path by one step. -/
theorem check_iff_prefix (bound : Bounded o h r) :
    check q o h r = true ↔ checkPrefix q o h r = true := by
  constructor
  · intro ok
    exact checkPrefix_iff.mpr (fun _ path live => (NativeCoverageTree.check_iff.mp ok).2 path live)
  · intro ok
    apply NativeCoverageTree.check_iff.mpr
    refine ⟨bound,?_⟩
    intro k u p n path live
    have enabled : (⟨p,n,.dupPos,.dupNeg⟩ : Move) ∈ First.moves u.net := (First.mem_moves ..).mpr live
    exact checkPrefix_iff.mp ok (bound (path.snoc ⟨_,next_fire enabled⟩)) path live

theorem uniform (mono : Monotone q) (bound : Bounded o h r) (sites : Pointwise q o r) :
    ∃ b, check (q b) o h r = true := by
  have prefixSites : PrefixPointwise q o h r := fun _ path live => sites path live
  obtain ⟨b,ok⟩ := (prefix_uniform_iff (q := q) (o := o) (h := h) (r := r) mono).mpr prefixSites
  exact ⟨b,(check_iff_prefix bound).mpr ok⟩

theorem uniform_iff (mono : Monotone q) : (∃ b, check (q b) o h r = true) ↔
    Bounded o h r ∧ Pointwise q o r := by
  constructor
  · rintro ⟨b,ok⟩
    obtain ⟨bound,cover⟩ := NativeCoverageTree.check_iff.mp ok
    exact ⟨bound,fun path live => ⟨b,cover path live⟩⟩
  · rintro ⟨bound,sites⟩
    exact uniform mono bound sites

end S8S10.PortOrigin.NativeUniformBudget
