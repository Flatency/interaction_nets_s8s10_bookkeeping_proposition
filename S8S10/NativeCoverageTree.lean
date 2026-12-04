import S8S10.SourcePrefixReplay
import S8S10.PortOriginFirst

namespace S8S10.PortOrigin.NativeCoverageTree

open Trace (Move)
open SourcePrefixReplay (Lookup)
open HistoryOracle (LiveFan)
open Schedule (Steps Terminal)

/-- Retain the before-net and the actual oracle decision in the new frame. -/
def next (o : Oracle) (r : RefState) (m : Move) : RefState :=
  ⟨contract nativeSignature r.net m.i m.j m.a m.b ((nativeRhs (o r m.i m.j) m.a m.b).getD default),
   frameOf o r m.i m.j m.a m.b :: r.past⟩

theorem next_fire (enabled : m ∈ First.moves r.net) :
    RefFire o r (frameOf o r m.i m.j m.a m.b) (next o r m) := by
  have live := (First.mem_moves ..).mp enabled
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total _ _ live.2.2.2.1 live.2.2.2.2.1 (o r m.i m.j))
  simpa [next,rule] using RefFire.fire live rule

theorem step_iff : RefStep o r u ↔ ∃ m ∈ First.moves r.net, next o r m = u := by
  constructor
  · rintro ⟨f,edge⟩
    cases edge with
    | @fire i j a b rhs active rule =>
      exact ⟨⟨i,j,a,b⟩,(First.mem_moves ..).mpr active,by simp [next,rule]⟩
  · rintro ⟨m,enabled,rfl⟩
    exact ⟨_,next_fire enabled⟩

def agrees (q : Lookup) (o : Oracle) (r : RefState) (m : Move) : Bool :=
  if m.a = .dupPos ∧ m.b = .dupNeg then q r m.i m.j == some (o r m.i m.j) else true

/-- Traverse every enabled move, including ordinary moves. At depth zero a
    remaining move certifies that a path exceeds the budget. -/
def check (q : Lookup) (o : Oracle) : Nat → RefState → Bool
  | 0, r => (First.moves r.net).isEmpty
  | k+1, r => (First.moves r.net).all fun m => agrees q o r m && check q o k (next o r m)

def Bounded (o : Oracle) (fuel : Nat) (r : RefState) : Prop :=
  ∀ {k u}, Steps (RefStep o) k r u → k ≤ fuel

def Covered (q : Lookup) (o : Oracle) (r : RefState) : Prop :=
  ∀ {k u p n}, Steps (RefStep o) k r u → LiveFan u p n → q u p n = some (o u p n)

theorem check_zero : check q o 0 r = true ↔ Terminal (RefStep o) r := by
  constructor
  · intro empty u edge
    obtain ⟨m,enabled,_⟩ := step_iff.mp edge
    simp [List.isEmpty_iff.mp empty] at enabled
  · intro terminal
    apply List.isEmpty_iff.mpr
    apply Classical.byContradiction
    intro nonempty
    obtain ⟨m,enabled⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact terminal _ ⟨_,next_fire enabled⟩

theorem check_succ : check q o (k+1) r = true ↔
    (∀ p n, LiveFan r p n → q r p n = some (o r p n)) ∧
    (∀ u, RefStep o r u → check q o k u = true) := by
  constructor
  · intro ok
    have every := List.all_eq_true.mp ok
    constructor
    · intro p n live
      have h := (Bool.and_eq_true_iff.mp (every ⟨p,n,.dupPos,.dupNeg⟩ ((First.mem_moves ..).mpr live))).1
      simpa [agrees] using h
    · intro u edge
      obtain ⟨m,enabled,rfl⟩ := step_iff.mp edge
      exact (Bool.and_eq_true_iff.mp (every m enabled)).2
  · rintro ⟨here,children⟩
    apply List.all_eq_true.mpr
    intro m enabled
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,children _ ⟨_,next_fire enabled⟩⟩
    unfold agrees
    split
    · next pair =>
        have live : LiveFan r m.i m.j := by simpa [pair.1,pair.2] using (First.mem_moves ..).mp enabled
        exact beq_iff_eq.mpr (here _ _ live)
    · rfl

/-- A successful check certifies the maximum path length and the lookup at
    each live fan on every possible prefix, including the initial state. -/
theorem check_iff : check q o fuel r = true ↔ Bounded o fuel r ∧ Covered q o r := by
  induction fuel generalizing r with
  | zero =>
    rw [check_zero]
    constructor
    · intro stop
      constructor
      · intro k u path
        cases path with
        | nil => exact Nat.le_refl _
        | cons edge _ => exact (stop _ edge).elim
      · intro k u p n path live
        cases path with
        | nil => exact ((ref_terminal_iff o r).mp stop _ _ _ _ live).elim
        | cons edge _ => exact (stop _ edge).elim
    · rintro ⟨bound,_⟩ u edge
      exact Nat.not_succ_le_zero 0 (bound (.cons edge .nil))
  | succ fuel ih =>
    rw [check_succ]
    constructor
    · rintro ⟨here,children⟩
      constructor
      · intro k u path
        cases path with
        | nil => exact Nat.zero_le _
        | cons edge tail => exact Nat.succ_le_succ ((ih.mp (children _ edge)).1 tail)
      · intro k u p n path live
        cases path with
        | nil => exact here p n live
        | cons edge tail => exact (ih.mp (children _ edge)).2 tail live
    · rintro ⟨bound,cover⟩
      refine ⟨fun _ _ live => cover .nil live,?_⟩
      intro u edge
      exact ih.mpr ⟨fun path => Nat.le_of_succ_le_succ (bound (.cons edge path)),
        fun path live => cover (.cons edge path) live⟩

/-- Return an uncovered pair and its full native history. With a global
    path bound, exhaustion at a leaf can only occur at a terminal. -/
def gap (q : Lookup) (o : Oracle) : Nat → RefState → Option (RefState × Nat × Nat)
  | 0, _ => none
  | k+1, r => (First.moves r.net).findSome? fun m =>
      if agrees q o r m then gap q o k (next o r m) else some (r,m.i,m.j)

theorem gap_sound (hit : gap q o fuel r = some (u,p,n)) :
    ∃ fs, Schedule.Trace (RefFire o) fs r u ∧ fs.length < fuel ∧
      LiveFan u p n ∧ q u p n ≠ some (o u p n) := by
  induction fuel generalizing r with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m,enabled,found⟩ := List.exists_of_findSome?_eq_some hit
    by_cases ok : agrees q o r m = true
    · simp only [if_pos ok] at found
      obtain ⟨fs,path,len,live,bad⟩ := ih found
      exact ⟨_ :: fs,.cons (next_fire enabled) path,Nat.succ_lt_succ len,live,bad⟩
    · simp only [if_neg ok,Option.some.injEq,Prod.mk.injEq] at found
      obtain ⟨rfl,rfl,rfl⟩ := found
      unfold agrees at ok
      split at ok
      · next pair =>
          exact ⟨[],.nil,Nat.zero_lt_succ _,by simpa [pair.1,pair.2] using (First.mem_moves ..).mp enabled,
            fun eq => ok (beq_iff_eq.mpr eq)⟩
      · exact (ok rfl).elim

theorem gap_none_iff (bound : Bounded o fuel r) : gap q o fuel r = none ↔ check q o fuel r = true := by
  induction fuel generalizing r with
  | zero =>
    have stop : Terminal (RefStep o) r := fun _ edge => Nat.not_succ_le_zero 0 (bound (.cons edge .nil))
    exact ⟨fun _ => check_zero.mpr stop, fun _ => rfl⟩
  | succ k ih =>
    rw [gap,List.findSome?_eq_none_iff,check,List.all_eq_true]
    constructor <;> intro h m enabled <;> have inner : Bounded o k (next o r m) :=
      fun path => Nat.le_of_succ_le_succ (bound (.cons ⟨_,next_fire enabled⟩ path))
    · have clear := h m enabled
      split at clear
      · next good => exact Bool.and_eq_true_iff.mpr ⟨good,(ih inner).mp clear⟩
      · contradiction
    · obtain ⟨ok,passed⟩ := Bool.and_eq_true_iff.mp (h m enabled)
      simp [ok,(ih inner).mpr passed]

theorem bounded_failure (bound : Bounded o fuel r) (failed : check q o fuel r = false) :
    ∃ u p n fs, gap q o fuel r = some (u,p,n) ∧ Schedule.Trace (RefFire o) fs r u ∧
      fs.length < fuel ∧ LiveFan u p n ∧ q u p n ≠ some (o u p n) := by
  cases found : gap q o fuel r with
  | none =>
    have passed := (gap_none_iff bound).mp found
    simp [failed] at passed
  | some entry =>
    obtain ⟨u,p,n⟩ := entry
    obtain ⟨fs,path⟩ := gap_sound found
    exact ⟨u,p,n,fs,rfl,path⟩

end S8S10.PortOrigin.NativeCoverageTree
