import S8S10.NativeLamFanEvents

/-! Finite Dyck-word algebra for one actual request stack. Balanced is a
    prefix-depth check on the event word, not an equality of stack results. -/
namespace S8S10.PortOrigin.NativeLamFanWord

open NativeLamFanEvents (Event applyEvent)

/-- Execute the finite word on one request's branch stack. -/
def run : List Event → List Bool → Option (List Bool)
  | [], stack => some stack
  | event :: rest, stack => (applyEvent event stack).bind (run rest)

/-- Scan prefix depth, rejecting a pop at depth zero. Branch bits do not
    influence balancing; they are retained by the actual stack execution. -/
def depth : List Event → Nat → Option Nat
  | [], n => some n
  | .idle :: rest, n => depth rest n
  | .push _ :: rest, n => depth rest (n+1)
  | .pop :: _, 0 => none
  | .pop :: rest, n+1 => depth rest n

/-- No negative prefix and no unmatched push at the end. -/
def Balanced (word : List Event) : Prop := depth word 0 = some 0

instance instDecidableBalanced (word : List Event) : Decidable (Balanced word) := by
  unfold Balanced
  infer_instance

theorem run_append (first second : List Event) (stack : List Bool) :
    run (first ++ second) stack = (run first stack).bind (run second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons event rest ih =>
    change (applyEvent event stack).bind (run (rest ++ second)) =
      ((applyEvent event stack).bind (run rest)).bind (run second)
    cases result : applyEvent event stack with
    | none => rfl
    | some middle => exact ih middle

/-- A successful execution on an auxiliary stack cannot inspect or remove
    an appended older stack. The whole older stack is preserved verbatim. -/
theorem run_append_base (hit : run word pending = some out) (base : List Bool) :
    run word (pending ++ base) = some (out ++ base) := by
  induction word generalizing pending out with
  | nil => cases hit; rfl
  | cons event rest ih =>
    cases event with
    | idle =>
      simp only [run,applyEvent,Option.bind_some] at hit ⊢
      exact ih hit
    | push bit =>
      simp only [run,applyEvent,Option.bind_some] at hit ⊢
      exact ih hit
    | pop =>
      cases pending with
      | nil => simp [run,applyEvent] at hit
      | cons bit tail =>
        simp only [run,applyEvent,Option.bind_some,List.cons_append] at hit ⊢
        exact ih hit

/-- The depth scanner is the length projection of actual word execution. -/
theorem run_length (word : List Event) (stack : List Bool) :
    (run word stack).map List.length = depth word stack.length := by
  induction word generalizing stack with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | idle => simpa only [run,applyEvent,Option.bind_some,depth] using ih stack
    | push bit => simpa only [run,applyEvent,Option.bind_some,depth,List.length_cons] using ih (bit::stack)
    | pop =>
      cases stack with
      | nil => rfl
      | cons bit tail => simpa only [run,applyEvent,Option.bind_some,depth,List.length_cons] using ih tail

/-- Executing the word on an empty auxiliary stack checks exactly the
    independent prefix-depth predicate. -/
theorem balanced_iff_run_empty : Balanced word ↔ run word [] = some [] := by
  constructor
  · intro balanced
    have lengths : (run word []).map List.length = some 0 := (run_length word []).trans balanced
    obtain ⟨out,hit,zero⟩ := Option.map_eq_some_iff.mp lengths
    have empty : out = [] := List.length_eq_zero_iff.mp zero
    simpa only [empty] using hit
  · intro hit
    change depth word 0 = some 0
    have lengths := run_length word []
    simpa only [hit,Option.map_some,List.length_nil] using lengths.symm

/-- A balanced event word is the identity on every incoming branch stack,
    including arbitrary markers and older tails. -/
theorem Balanced.run (balanced : Balanced word) (stack : List Bool) :
    run word stack = some stack := by
  simpa only [List.nil_append] using run_append_base (balanced_iff_run_empty.mp balanced) stack

theorem Balanced.nil : Balanced [] := rfl

theorem Balanced.idle (balanced : Balanced word) : Balanced (.idle :: word) := balanced

theorem Balanced.append (first : Balanced left) (second : Balanced right) :
    Balanced (left ++ right) := by
  apply balanced_iff_run_empty.mpr
  simp only [run_append,first.run [],Option.bind_some,second.run []]

theorem Balanced.wrap (balanced : Balanced word) (bit : Bool) :
    Balanced (.push bit :: (word ++ [.pop])) := by
  apply balanced_iff_run_empty.mpr
  change NativeLamFanWord.run (word ++ [.pop]) [bit] = some []
  rw [run_append,balanced.run [bit]]
  rfl

private theorem failure_split (failed : run word stack = none) :
    ∃ before after, word = before ++ .pop :: after ∧ run before stack = some [] := by
  induction word generalizing stack with
  | nil => simp [run] at failed
  | cons event rest ih =>
    cases next : applyEvent event stack with
    | none =>
      cases event with
      | idle => simp [applyEvent] at next
      | push bit => simp [applyEvent] at next
      | pop =>
        cases stack with
        | nil => exact ⟨[],rest,rfl,rfl⟩
        | cons bit tail => simp [applyEvent] at next
    | some nextStack =>
      have remaining : run rest nextStack = none := by simpa only [run,next,Option.bind_some] using failed
      obtain ⟨before,after,split,empty⟩ := ih remaining
      refine ⟨event::before,after,?_,?_⟩
      · simp only [List.cons_append,split]
      · simpa only [run,next,Option.bind_some] using empty

/-- Failure of the prefix-depth scan exposes its first underflow: a
    balanced prefix followed by a pop at depth zero. Later pushes may restore
    a consumed marker, so underflow is not a reader-mismatch certificate. -/
theorem first_underflow (failed : depth word 0 = none) :
    ∃ before after, word = before ++ .pop :: after ∧ Balanced before := by
  have emptyRun : run word [] = none := by
    cases result : run word [] with
    | none => rfl
    | some out =>
      have impossible : some out.length = none := by
        simpa only [result,Option.map_some] using (run_length word []).trans failed
      contradiction
  obtain ⟨before,after,split,empty⟩ := failure_split emptyRun
  exact ⟨before,after,split,balanced_iff_run_empty.mpr empty⟩

/-- The first underflow would consume the protected marker on a real
    nonempty base stack. The preceding balanced prefix leaves it untouched;
    a later matching push may restore it. -/
theorem first_marker_pop (failed : depth word 0 = none) (bit : Bool) (tail : List Bool) :
    ∃ before after, word = before ++ .pop :: after ∧ Balanced before ∧
      run before (bit::tail) = some (bit::tail) ∧
      run (before ++ [.pop]) (bit::tail) = some tail := by
  obtain ⟨before,after,split,balanced⟩ := first_underflow failed
  refine ⟨before,after,split,balanced,balanced.run _,?_⟩
  simp only [run_append,balanced.run (bit::tail),Option.bind_some,run,applyEvent]

/-- Every finite word either balances, has a first depth-zero pop, or
    preserves the base stack beneath a nonempty pending-push prefix. This
    does not claim that a pending bit differs from the protected marker. -/
theorem balance_or_obstruction (word : List Event) :
    Balanced word ∨
    (∃ before after, word = before ++ .pop :: after ∧ Balanced before) ∨
    (∃ pending, pending ≠ [] ∧ depth word 0 = some pending.length ∧
      ∀ base, run word base = some (pending ++ base)) := by
  cases result : run word [] with
  | none =>
    obtain ⟨before,after,split,empty⟩ := failure_split result
    exact .inr (.inl ⟨before,after,split,balanced_iff_run_empty.mpr empty⟩)
  | some pending =>
    cases pending with
    | nil => exact .inl (balanced_iff_run_empty.mpr result)
    | cons bit tail =>
      refine .inr (.inr ⟨bit::tail,by simp,?_,?_⟩)
      · simpa only [result,Option.map_some] using (run_length word []).symm
      · intro base
        simpa only [List.nil_append] using run_append_base result base

/-- A depth-zero pop followed by a physically matching push restores the
    actual head. Such a word need not satisfy Balanced, which is sufficient
    for all base stacks but does not characterize every successful context. -/
theorem pop_push_same (bit : Bool) (tail : List Bool) (rest : List Event) :
    run (.pop :: .push bit :: rest) (bit :: tail) = run rest (bit :: tail) := rfl

/-- A different pushed bit changes the exposed head at this local pair.
    Subsequent events are intentionally not claimed to preserve that change. -/
theorem pop_push_changed (old new : Bool) (tail : List Bool) (different : old ≠ new) :
    run [.pop,.push new] (old :: tail) = some (new :: tail) ∧
    run [.pop,.push new] (old :: tail) ≠ some (old :: tail) := by
  constructor
  · rfl
  · intro same
    have heads := congrArg List.head? (Option.some.inj same)
    exact different (Option.some.inj heads).symm

/-- A structural grammar for preserving one exposed marker. Balanced
    words preserve the whole stack; append composes preserving segments;
    restore pops this marker, runs a balanced inner word on the older tail,
    then pushes the same marker back. No run-result equality is a constructor. -/
inductive Marked (bit : Bool) : List Event → Prop where
  | balanced (safe : Balanced word) : Marked bit word
  | append (left : Marked bit first) (right : Marked bit second) : Marked bit (first ++ second)
  | restore (inner : Balanced word) : Marked bit (.pop :: (word ++ [.push bit]))

/-- A structural marked-word certificate preserves this marker and every
    older tail, including restoration intervals which fail the Dyck check. -/
theorem Marked.run (marked : Marked bit word) (tail : List Bool) :
    run word (bit :: tail) = some (bit :: tail) := by
  induction marked with
  | balanced safe => exact safe.run _
  | append left right ihLeft ihRight =>
    rw [run_append,ihLeft]
    exact ihRight
  | restore inner =>
    change NativeLamFanWord.run (_ ++ [.push bit]) tail = some (bit::tail)
    rw [run_append,inner.run tail]
    rfl

/-- An ordinary reader step may occur between preserving segments. -/
theorem Marked.idle (marked : Marked bit word) : Marked bit (.idle :: word) :=
  .append (.balanced (Balanced.idle Balanced.nil)) marked

/-- The restored head is exactly the pushed bit, after a balanced inner
    word has preserved the older tail. This is a local segment equation. -/
theorem restore_segment (inner : Balanced word) (old restored : Bool) (tail : List Bool) :
    run (.pop :: (word ++ [.push restored])) (old :: tail) = some (restored :: tail) := by
  change run (word ++ [.push restored]) tail = some (restored::tail)
  rw [run_append,inner.run tail]
  rfl

/-- After structurally correct marked segments, the first displayed wrong
    restoration flips the exposed marker and preserves its older tail.
    Later events may repair it; no global readback mismatch is concluded. -/
theorem first_wrong_restore (certifiedPrefix : Marked bit before) (inner : Balanced middle)
    (tail : List Bool) :
    run (before ++ .pop :: (middle ++ [.push (!bit)])) (bit :: tail) = some ((!bit) :: tail) ∧
    run (before ++ .pop :: (middle ++ [.push (!bit)])) (bit :: tail) ≠ some (bit :: tail) := by
  have changed : run (before ++ .pop :: (middle ++ [.push (!bit)])) (bit :: tail) =
      some ((!bit) :: tail) := by
    rw [run_append,certifiedPrefix.run tail]
    exact restore_segment inner bit (!bit) tail
  refine ⟨changed,?_⟩
  intro same
  have heads := (List.cons.inj (Option.some.inj (changed.symm.trans same))).1
  cases bit <;> contradiction

end S8S10.PortOrigin.NativeLamFanWord
