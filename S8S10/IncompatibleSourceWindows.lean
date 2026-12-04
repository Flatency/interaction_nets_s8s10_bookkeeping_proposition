import S8S10.SourceHistorySearch
import S8S10.SourceEventExchange
import S8S10.SourceExhaustion

namespace S8S10.PortOrigin.IncompatibleSourceWindows

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step check firstEvent)
open RepeatedRecognition (CopyKey sourceKey)

/-- (λx. x x) ((λy. y) I). The inner call may contract before it is
    duplicated, or the left residual may contract after duplication. -/
def source : Term := .app (.lam (.app (.var 0) (.var 0))) (.app (.lam (.var 0)) (.lam (.var 0)))

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]

def copies (leftCopy : Bool) : List Addr := if leftCopy then [[.fn,.body,.fn]] else []

def key (leftCopy : Bool) : CopyKey :=
  ⟨⟨[.arg,.arg],copies leftCopy⟩,⟨[.arg,.fn],copies leftCopy⟩⟩

/-- Read the actual variable under λy and follow its de Bruijn binding
    before recording either mark. The two observations have the same
    source origins but different copy histories. -/
def observe (leftCopy : Bool) : Marked → Addr → Marked → Option (Mark × Mark) :=
  SourceEventExchange.event fun _ redex _ => do
    guard (sourceKey redex [] = some (key leftCopy))
    let atVar : Addr := [.fn,.body]
    let atBinder ← Source.binderAt redex.erase atVar
    return (← RepeatedSource.markAt redex atVar, ← RepeatedSource.markAt redex atBinder)

def witness (leftCopy : Bool) : List Addr := if leftCopy then [[],[.fn]] else [[.arg]]

theorem each_row (i : Bool) : firstEvent (observe i) (initial source) (witness i) =
    some (some (⟨[.arg,.fn,.body],copies i⟩,⟨[.arg,.fn],copies i⟩)) := by cases i <;> decide

/-- An exhaustive check that reaches no successors at depth zero also
    bounds the length of every legal script, with no scheduling proviso. -/
theorem length_of_check (ok : check accept fuel s = true) (leg : run s xs = some u) : xs.length ≤ fuel :=
  SourceExhaustion.length_of_check ok leg

/-- Even permitting arbitrary finite scripts, the two lexical wires can
    never both be observed on one history of this closed term. -/
theorem no_common_history (xs : List Addr) : ¬ SourceHistorySearch.Exposes observe (initial source) xs := by
  intro seen
  obtain ⟨w,read⟩ := seen false
  obtain ⟨_,logged,_⟩ := Option.map_eq_some_iff.mp read
  have leg := (FiniteSourceHistory.log_legal (emit := observe false) xs (initial source)).symm
  obtain ⟨u,finish⟩ := Option.isSome_iff_exists.mp (leg.trans (by simp [logged]))
  have bound : xs.length ≤ 4 := length_of_check
    (accept := fun _ => true) (by decide +kernel : check _ 4 (initial source) = true) finish
  have yes := SourceHistorySearch.search_iff.mpr ⟨xs,bound,seen⟩
  have no : (SourceHistorySearch.search observe 4 (initial source)).isSome = false := by decide +kernel
  rw [no] at yes
  contradiction

end S8S10.PortOrigin.IncompatibleSourceWindows
