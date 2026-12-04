import Std

/-! Finite and infinite schedules for a single reduction relation. Instantiate the
state type with full configurations, or with a quotient whose reduction is well-defined.
Observation is a separate map applied to endpoints. -/
namespace S8S10.Schedule

universe u v w
variable {S : Type u} {L : Type v} {O : Type w}
variable {R : S → S → Prop} {E : S → L → S → Prop}

inductive Steps (R : S → S → Prop) : Nat → S → S → Prop where
  | nil : Steps R 0 s s
  | cons (edge : R s u) (tail : Steps R n u t) : Steps R (n + 1) s t

inductive Trace (E : S → L → S → Prop) : List L → S → S → Prop where
  | nil : Trace E [] s s
  | cons (edge : E s label u) (tail : Trace E labels u t) : Trace E (label :: labels) s t

def Unlabelled (E : S → L → S → Prop) (s t : S) : Prop := ∃ label, E s label t

theorem Trace.steps (path : Trace E labels s t) :
    Steps (Unlabelled E) labels.length s t := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih => exact .cons ⟨_, edge⟩ ih

theorem Steps.snoc (path : Steps R n s u) (last : R u t) : Steps R (n+1) s t := by
  induction path with
  | nil => exact .cons last .nil
  | cons edge _ ih => exact .cons edge (ih last)

def Terminal (R : S → S → Prop) (s : S) : Prop := ∀ t, ¬ R s t

def TerminalObservation (R : S → S → Prop) (observe : S → O) (s : S) (output : O) : Prop :=
  ∃ n t, Steps R n s t ∧ Terminal R t ∧ observe t = output

def InfiniteRun (R : S → S → Prop) (s : S) : Prop :=
  ∃ run : Nat → S, run 0 = s ∧ ∀ i, R (run i) (run (i+1))

/-- `some (n,t)` records a maximal finite run; `none` records an infinite one. -/
inductive MaximalRun (R : S → S → Prop) (s : S) : Option (Nat × S) → Prop where
  | finite (path : Steps R n s t) (normal : Terminal R t) : MaximalRun R s (some (n,t))
  | infinite (run : InfiniteRun R s) : MaximalRun R s none

def Diamond (R : S → S → Prop) : Prop :=
  ∀ {s a b}, R s a → R s b → a = b ∨ ∃ d, R a d ∧ R b d

/-- Taking any available step consumes exactly one step of the distance to a
known terminal. The common successor in a proper diamond is one edge from each arm. -/
theorem strip (diamond : Diamond R) (path : Steps R n s t) (normal : Terminal R t) :
    ∀ {u}, R s u → ∃ m, n = m+1 ∧ Steps R m u t := by
  induction path with
  | nil =>
    intro _ edge
    exact False.elim (normal _ edge)
  | cons first tail ih =>
    intro u edge
    rcases diamond first edge with eq | ⟨_, along, across⟩
    · subst u
      exact ⟨_, rfl, tail⟩
    · obtain ⟨m, hm, rest⟩ := ih normal along
      exact ⟨m+1, by omega, .cons across rest⟩

/-- Every finite prefix extends to the same full terminal with the remaining length. -/
theorem completePrefix (diamond : Diamond R) (path : Steps R n s t) (normal : Terminal R t)
    (pre : Steps R k s u) : ∃ r, k+r=n ∧ Steps R r u t := by
  induction pre generalizing n with
  | nil => exact ⟨n, Nat.zero_add n, path⟩
  | cons edge _ ih =>
    obtain ⟨m, hm, tail⟩ := strip diamond path normal edge
    obtain ⟨r, hr, rest⟩ := ih tail
    exact ⟨r, by omega, rest⟩

theorem InfiniteRun.prefixOfLength (run : InfiniteRun R s) (k : Nat) :
    ∃ u, Steps R k s u := by
  obtain ⟨f, rfl, edge⟩ := run
  suffices h : Steps R k (f 0) (f k) from ⟨_, h⟩
  induction k with
  | zero => exact .nil
  | succ k ih => exact ih.snoc (edge k)

theorem randomDescent (diamond : Diamond R) (path : Steps R n s t) (normal : Terminal R t) :
    (∀ {k u}, Steps R k s u → Terminal R u → u = t ∧ k = n) ∧ ¬ InfiniteRun R s := by
  constructor
  · intro k u pre endpoint
    obtain ⟨r, hr, rest⟩ := completePrefix diamond path normal pre
    cases rest with
    | nil => exact ⟨rfl, by omega⟩
    | cons edge _ => exact False.elim (endpoint _ edge)
  · intro run
    obtain ⟨_, pre⟩ := run.prefixOfLength (n+1)
    obtain ⟨_, hr, _⟩ := completePrefix diamond path normal pre
    omega

theorem maximalOutcome (diamond : Diamond R) (path : Steps R n s t) (normal : Terminal R t)
    (run : MaximalRun R s outcome) : outcome = some (n,t) := by
  obtain ⟨finite, stops⟩ := randomDescent diamond path normal
  cases run with
  | finite pre endpoint =>
    obtain ⟨rfl, rfl⟩ := finite pre endpoint
    rfl
  | infinite seq => exact False.elim (stops seq)

theorem observation_unique (diamond : Diamond R) (observe : S → O)
    (a : TerminalObservation R observe s x) (b : TerminalObservation R observe s y) : x = y := by
  obtain ⟨_, _, path, normal, rfl⟩ := a
  obtain ⟨_, _, pre, endpoint, rfl⟩ := b
  obtain ⟨eq, _⟩ := (randomDescent diamond path normal).1 pre endpoint
  exact congrArg observe eq.symm

end S8S10.Schedule
