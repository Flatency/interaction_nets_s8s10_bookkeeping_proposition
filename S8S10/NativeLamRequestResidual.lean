import S8S10.NativeLamRequestCut

/-! Exact stack residuals of an extracted actual request cut. Complete-word
or residual execution can restore a marker after the cut without requiring
that the prefix, or prefix plus its first request push, already restores it.
All conclusions below concern the selected request key, not every key. -/
namespace S8S10.PortOrigin.NativeLamRequestResidual

open NativeLamFanEvents (Event applyEvent)
open NativeLamFanWord (run run_append Marked)
open NativeLamFanTrace (Events)
open NativeLamRequestCut (Cut)
open NativeLamEventSurvival (Key)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point)
open FanContext (push)

/-- The actual prefix supplies its middle stack. No balance or marker
condition on that prefix is needed to execute a later residual word. -/
theorem prefix_residual_run [DecidableEq K] {key : Nat → Tag → K}
    (path : Events g key target p owners before c) (rest : List Event) :
    run (before ++ rest) (p.cursor.2 target) = run rest (c.cursor.2 target) := by
  rw [run_append,path.effect]
  rfl

/-- Swapping one idle lambda event with its adjacent push leaves execution
unchanged for every prefix, residual and initial stack, including underflow.
This word equation alone does not construct a physical post-copy path. -/
theorem run_push_idle_swap (before rest : List Event) (bit : Bool) (stack : List Bool) :
    run (before ++ .push bit :: .idle :: rest) stack =
      run (before ++ .idle :: .push bit :: rest) stack := by
  rw [run_append,run_append]
  rfl

/-- Remove only stack-inert idle events; push bits and pop order remain. -/
def eraseIdle : List Event → List Event
  | [] => []
  | .idle :: rest => eraseIdle rest
  | .push bit :: rest => .push bit :: eraseIdle rest
  | .pop :: rest => .pop :: eraseIdle rest

theorem run_erase_idle (word : List Event) (stack : List Bool) :
    run (eraseIdle word) stack = run word stack := by
  induction word generalizing stack with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | idle => simpa only [eraseIdle,run,applyEvent,Option.bind_some] using ih stack
    | push bit => simpa only [eraseIdle,run,applyEvent,Option.bind_some] using ih (bit :: stack)
    | pop =>
      cases stack with
      | nil => rfl
      | cons bit tail => simpa only [eraseIdle,run,applyEvent,Option.bind_some] using ih tail

theorem run_eq_of_erase_idle (same : eraseIdle left = eraseIdle right) (stack : List Bool) :
    run left stack = run right stack := by
  rw [← run_erase_idle left,← run_erase_idle right,same]

end S8S10.PortOrigin.NativeLamRequestResidual

namespace S8S10.PortOrigin.NativeLamFanTrace

open NativeLamFanWord (run)
open NativeLamRequestResidual (eraseIdle run_eq_of_erase_idle)

/-- A finite word calculation determines the selected stack at the actual
path's terminal point. The initial stack is unrestricted, including empty. -/
theorem Events.stack_of_run [DecidableEq K] {key : Nat → Tag → K}
    (path : Events g key target p owners word z)
    (executed : run word (p.cursor.2 target) = some out) : z.cursor.2 target = out :=
  Option.some.inj (path.effect.symm.trans executed)

theorem Events.head_of_run [DecidableEq K] {key : Nat → Tag → K}
    (path : Events g key target p owners word z)
    (executed : run word (p.cursor.2 target) = some (bit :: tail)) :
    z.cursor.2 target = bit :: tail := path.stack_of_run executed

theorem Events.head_of_run_exists [DecidableEq K] {key : Nat → Tag → K}
    (path : Events g key target p owners word z)
    (executed : ∃ tail, run word (p.cursor.2 target) = some (bit :: tail)) :
    ∃ tail, z.cursor.2 target = bit :: tail := by
  obtain ⟨tail,hit⟩ := executed
  exact ⟨tail,path.head_of_run hit⟩

/-- Two actual continuations may have different event words. Agreement is
proved by their finite stack programs, not assumed for their reader outputs. -/
theorem Events.stack_eq_of_run_eq [DecidableEq K] [DecidableEq L]
    {leftKey : Nat → Tag → K} {rightKey : Nat → Tag → L}
    (leftPath : Events leftNet leftKey leftTarget p leftOwners leftWord z)
    (rightPath : Events rightNet rightKey rightTarget q rightOwners rightWord w)
    (sameRun : run leftWord (p.cursor.2 leftTarget) = run rightWord (q.cursor.2 rightTarget)) :
    z.cursor.2 leftTarget = w.cursor.2 rightTarget :=
  Option.some.inj (leftPath.effect.symm.trans (sameRun.trans rightPath.effect))

/-- Equal input stacks and words differing only by idle insertions suffice
for exact terminal stack agreement, with no relationship between owner IDs. -/
theorem Events.stack_eq_of_erase_idle [DecidableEq K] [DecidableEq L]
    {leftKey : Nat → Tag → K} {rightKey : Nat → Tag → L}
    (leftPath : Events leftNet leftKey leftTarget p leftOwners leftWord z)
    (rightPath : Events rightNet rightKey rightTarget q rightOwners rightWord w)
    (initial : p.cursor.2 leftTarget = q.cursor.2 rightTarget)
    (sameWord : eraseIdle leftWord = eraseIdle rightWord) :
    z.cursor.2 leftTarget = w.cursor.2 rightTarget := by
  apply leftPath.stack_eq_of_run_eq rightPath
  rw [initial]
  exact run_eq_of_erase_idle sameWord _

end S8S10.PortOrigin.NativeLamFanTrace

namespace S8S10.PortOrigin.NativeLamRequestCut

open NativeLamFanEvents (Event applyEvent)
open NativeLamFanWord (run Marked)
open NativeLamFanTrace (Events)
open NativeLamEventSurvival (Key)
open NativeRetainedFanNames (labelKey)
open NativeLamRequestResidual (prefix_residual_run)
open FanContext (push)

/-- The exact complete old word runs as the residual suffix on the actual
cut stack. Unmatched pushes or pops of the prefix are retained in that stack. -/
theorem Cut.residual_run (cut : Cut r f p owners word z) :
    run word (p.cursor.2 (labelKey r f.negativeId .dupNeg)) =
      run cut.afterWord (cut.point.cursor.2 (labelKey r f.negativeId .dupNeg)) := by
  calc
    run word (p.cursor.2 (labelKey r f.negativeId .dupNeg)) =
        run (cut.beforeWord ++ cut.afterWord) (p.cursor.2 (labelKey r f.negativeId .dupNeg)) :=
      congrArg (fun events => run events (p.cursor.2 (labelKey r f.negativeId .dupNeg))) cut.words
    _ = _ := prefix_residual_run cut.prefixPath.forget cut.afterWord

/-- Any verified complete-word execution determines the actual terminal
request stack, even if its first-contact prefix is not Marked. -/
theorem Cut.terminal_stack_of_run (cut : Cut r f p owners word z)
    (executed : run word (p.cursor.2 (labelKey r f.negativeId .dupNeg)) = some out) :
    z.cursor.2 (labelKey r f.negativeId .dupNeg) = out := by
  rw [cut.residual_run] at executed
  exact Option.some.inj (cut.suffixPath.effect.symm.trans executed)

/-- A full-word Marked proof constrains the residual execution at the cut,
not the intermediate cut stack itself. The restored bit need not equal the
first request's physical branch. -/
theorem Cut.residual_run_of_marked (cut : Cut r f p owners word z)
    (marked : Marked bit word)
    (initial : p.cursor.2 (labelKey r f.negativeId .dupNeg) = bit :: tail) :
    run cut.afterWord (cut.point.cursor.2 (labelKey r f.negativeId .dupNeg)) = some (bit :: tail) := by
  rw [← cut.residual_run,initial]
  exact marked.run tail

theorem Cut.terminal_stack_of_marked (cut : Cut r f p owners word z)
    (marked : Marked bit word)
    (initial : p.cursor.2 (labelKey r f.negativeId .dupNeg) = bit :: tail) :
    z.cursor.2 (labelKey r f.negativeId .dupNeg) = bit :: tail := by
  apply cut.terminal_stack_of_run
  rw [initial]
  exact marked.run tail

/-- The actual old suffix after its request push and lambda event determines
the precise execution needed from the corresponding pushed body stack. -/
theorem Cut.body_residual_run (cut : Cut r f p owners word z)
    (split : cut.afterWord = .push cut.branch :: .idle :: rest) :
    run rest (cut.branch :: cut.point.cursor.2 (labelKey r f.negativeId .dupNeg)) =
      some (z.cursor.2 (labelKey r f.negativeId .dupNeg)) := by
  simpa only [split,run,applyEvent,Option.bind_some] using cut.suffixPath.effect

/-- A real post-copy body continuation can use a different residual word,
provided its execution on this actual body stack agrees with the old
residual. No whole-tree reading or prefix-marker premise is introduced. -/
theorem Cut.body_suffix_stack_eq_of_run_eq (cut : Cut r f p owners word z)
    (split : cut.afterWord = .push cut.branch :: .idle :: oldRest)
    {newKey : Nat → Tag → Key}
    (suffixPath : Events newNet newKey (labelKey r f.negativeId .dupNeg)
      ⟨env,(e,push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩
      newOwners newRest finish)
    (sameRun : run newRest (cut.branch :: cut.point.cursor.2 (labelKey r f.negativeId .dupNeg)) =
      run oldRest (cut.branch :: cut.point.cursor.2 (labelKey r f.negativeId .dupNeg))) :
    finish.cursor.2 (labelKey r f.negativeId .dupNeg) =
      z.cursor.2 (labelKey r f.negativeId .dupNeg) := by
  have newRun : run newRest (cut.branch :: cut.point.cursor.2 (labelKey r f.negativeId .dupNeg)) =
      some (finish.cursor.2 (labelKey r f.negativeId .dupNeg)) := by
    simpa only [push,if_pos rfl] using suffixPath.effect
  exact Option.some.inj (newRun.symm.trans (sameRun.trans (cut.body_residual_run split)))

/-- An unchanged residual event word is sufficient: the actual new body
path automatically finishes with the old terminal request stack. -/
theorem Cut.body_suffix_stack_eq (cut : Cut r f p owners word z)
    (split : cut.afterWord = .push cut.branch :: .idle :: rest)
    {newKey : Nat → Tag → Key}
    (suffixPath : Events newNet newKey (labelKey r f.negativeId .dupNeg)
      ⟨env,(e,push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩
      newOwners rest finish) :
    finish.cursor.2 (labelKey r f.negativeId .dupNeg) =
      z.cursor.2 (labelKey r f.negativeId .dupNeg) :=
  cut.body_suffix_stack_eq_of_run_eq split suffixPath rfl

/-- The complete old Marked word restores the selected marker at the actual
new terminal point. The first request branch may differ from that marker,
and its prefix need not restore the marker on its own. -/
theorem Cut.body_suffix_head_of_marked (cut : Cut r f p owners word z)
    (split : cut.afterWord = .push cut.branch :: .idle :: rest)
    {newKey : Nat → Tag → Key}
    (suffixPath : Events newNet newKey (labelKey r f.negativeId .dupNeg)
      ⟨env,(e,push (labelKey r f.negativeId .dupNeg) cut.branch cut.point.cursor.2)⟩
      newOwners rest finish)
    (marked : Marked bit word)
    (initial : p.cursor.2 (labelKey r f.negativeId .dupNeg) = bit :: tail) :
    finish.cursor.2 (labelKey r f.negativeId .dupNeg) = bit :: tail :=
  (cut.body_suffix_stack_eq split suffixPath).trans (cut.terminal_stack_of_marked marked initial)

end S8S10.PortOrigin.NativeLamRequestCut
