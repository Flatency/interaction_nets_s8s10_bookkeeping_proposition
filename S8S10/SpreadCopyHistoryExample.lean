import S8S10.SpreadCopyHistorySpec

namespace S8S10.PortOrigin.SpreadCopyHistoryExample

open Source (Addr)
open SpreadCopyDevelopment (Window Contact expose groups answerAt)
open Schedule (Steps)
open FiniteSourceHistory (initial run step)

/-- S = (λy.y y) T, T = (λx.(E x) x) K, E = λz.(λu.I) (z z). -/
def erasing : Term := .lam (.app (.lam (.lam (.var 0))) (.app (.var 0) (.var 0)))
def inner : Term := .app (.lam (.app (.app erasing (.var 0)) (.var 0))) NestedSpreadRecognition.projection
def source := Term.app (.lam (.app (.var 0) (.var 0))) inner

theorem closed : source.Closed := by simp [source,inner,erasing,NestedSpreadRecognition.projection,Term.Closed,Term.Scoped]

private def start := refInit (fun _ => true) source
private def steps : List PortOrigin.Trace.Move :=
  [⟨2,1,.lam,.app⟩,⟨6,5,.lam,.app⟩,⟨17,16,.lam,.dupNeg⟩,⟨18,23,.lam,.dupNeg⟩]
def encounter := PortOrigin.Trace.runScript start steps
theorem reached (o : Oracle) : Steps (RefStep o) 4 start encounter :=
  PortOrigin.Trace.script_reachable o start steps (by decide +kernel)
def site := (SpreadCopyMeeting.locate encounter 22 27).get (by decide +kernel)
theorem found : SpreadCopyMeeting.locate encounter 22 27 = some site := (Option.some_get _).symm

def call (right : Bool) : Addr := [if right then .arg else .fn]
def grow (right : Bool) : Addr := call right ++ [.fn,.body,.fn]

inductive Stage | original | duplicated | erased deriving DecidableEq, Repr
def script (b : Bool) : Stage → List Addr
  | .original => [[]]
  | .duplicated => [[],grow b]
  | .erased => [[],grow b,grow b]

private theorem exposed (b : Bool) (s : Stage) : (expose site source (script b s) (call b) [] [.body]).isSome := by
  cases b <;> cases s <;> decide +kernel

def window (b : Bool) (s : Stage) := (expose site source (script b s) (call b) [] [.body]).get (exposed b s)

def leftUses : Stage → List Addr
  | .original => [[.fn,.arg]]
  | .duplicated => [[.fn,.arg,.fn],[.fn,.arg,.arg]]
  | .erased => []

/-- In either dynamic call the left socket first gains and then loses
    both occurrences. Its right-hand sibling still has one genuine use. -/
theorem sockets (b : Bool) (s : Stage) :
    ∃ u, run (initial source) (script b s ++ [call b]) = some u ∧
      (∀ i j, SpreadCopyDevelopment.targetTable (window b s) (FrontCopyReplay.decode encounter) u 22 27 i j =
        some (if i = j then (if i then [[.arg]] else leftUses s) else [])) ∧
      BindingChoice.select (SpreadCopyDevelopment.targetTable (window b s) (FrontCopyReplay.decode encounter) u 22 27) =
        (if s = .erased then none else some true) := by
  have l : groups (window b s) false = leftUses s := by cases b <;> cases s <;> decide +kernel
  have rr : groups (window b s) true = [[.arg]] := by cases b <;> cases s <;> decide +kernel
  obtain ⟨u,_,legal,cells,bit⟩ := SpreadCopyDevelopment.observed closed (reached FrontCopyFanHistory.compareRequests) found (window b s)
  refine ⟨u,legal,fun i j => ?_,?_⟩
  · rw [cells]; cases i <;> simp [l,rr]
  · rw [bit,l,rr]; cases s <;> rfl

theorem distinct_calls (s : Stage) :
    (window false s).binderMark.origin = (window true s).binderMark.origin ∧
    (window false s).varMark.origin = (window true s).varMark.origin ∧
    (window false s).binderMark.copies = [[.fn,.body,.fn]] ∧
    (window true s).binderMark.copies = [[.fn,.body,.arg]] ∧
    (window false s).varMark.copies ≠ (window true s).varMark.copies := by
  cases s <;> decide +kernel

private def both := (run (initial source) [[],call false,call true]).get (by decide +kernel)

/-- Contract both copies of T after the enclosing beta. The selected
    variable at the second use of x binds inside its own K. The opposite
    K has the same source lambda and a different dynamic mark. -/
theorem both_calls (b : Bool) :
    run (initial source) [[],call b,call (!b)] = some both ∧
    (∀ j, Source.binderAt both.erase (call b ++ [.arg,.body,.body]) = some (call j ++ [.arg]) ↔ b = j) ∧
    ∃ l r, RepeatedSource.markAt both (call b ++ [.arg]) = some l ∧
      RepeatedSource.markAt both (call (!b) ++ [.arg]) = some r ∧ l.origin = r.origin ∧ l.copies ≠ r.copies := by
  refine ⟨by cases b <;> decide +kernel,fun j => by cases b <;> cases j <;> decide +kernel,?_⟩
  let left := RepeatedSource.markAt both (call b ++ [.arg])
  let right := RepeatedSource.markAt both (call (!b) ++ [.arg])
  refine ⟨left.getD ⟨[],[]⟩,right.getD ⟨[],[]⟩,?_,?_,?_⟩ <;> cases b <;> decide +kernel

/-- Searching all current variable/owner locations cannot recover the erased
    arm. The fallback reads the earlier complete redex for this same site. -/
theorem archived (b : Bool) :
    answerAt site source (script b .duplicated) (call b) = some true ∧
    answerAt site source (script b .erased) (call b) = none ∧
    SpreadCopyDevelopment.queryWith (fun _ => ⟨script b .erased,call b⟩) encounter 22 27 = some true :=
  ⟨by cases b <;> decide +kernel,by cases b <;> decide +kernel,
    (SpreadCopyDevelopment.query_agrees closed (reached FrontCopyFanHistory.compareRequests) _).trans
      (SpreadCopyMeeting.answer closed (reached FrontCopyFanHistory.compareRequests) found)⟩

end S8S10.PortOrigin.SpreadCopyHistoryExample
