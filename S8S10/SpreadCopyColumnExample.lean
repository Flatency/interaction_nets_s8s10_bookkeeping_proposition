import S8S10.SpreadCopyHistoryExample
import S8S10.SpreadCopyPairingSpec

namespace S8S10.PortOrigin.SpreadCopyColumnExample

open Source (Addr)
open SpreadCopyHistoryExample (Stage erasing leftUses)
open SpreadCopyCrossing (rows cols)

/-- Here E is in the body of the *argument* lambda. Inner source steps
    change the occurrence coordinate, leaving both copy branches live. -/
def source := Term.app ReferenceExamples.dupTerm (.lam (.app (.app erasing (.var 0)) (.var 0)))
private theorem closed : source.Closed := by simp [source,ReferenceExamples.dupTerm,erasing,Term.Closed,Term.Scoped]

private def start := refInit (fun _ => true) source
private def script : List PortOrigin.Trace.Move := [⟨2,1,.lam,.app⟩,⟨5,4,.lam,.dupNeg⟩,⟨16,3,.lam,.app⟩]
def encounter := PortOrigin.Trace.runScript start script
private theorem reached : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) 3 start encounter :=
  PortOrigin.Trace.script_reachable _ start script (by decide +kernel)
def site := (SpreadCopyCrossing.locate encounter 18 15).get (by decide +kernel)
private theorem found : SpreadCopyCrossing.locate encounter 18 15 = some site := (Option.some_get _).symm

private def moves : Stage → List Addr
  | .original => []
  | .duplicated => [[.arg,.body,.fn]]
  | .erased => [[.arg,.body,.fn],[.arg,.body,.fn]]

private theorem exposed (s : Stage) : (SpreadCopyCrossing.expose site source (moves s) [] []).isSome := by
  cases s <;> decide +kernel
private def w (s : Stage) := (SpreadCopyCrossing.expose site source (moves s) [] []).get (exposed s)

theorem four_cells (s : Stage) :
    ∃ u, FiniteSourceHistory.run (FiniteSourceHistory.initial source) (moves s ++ [[]]) = some u ∧
      (∀ i j, SpreadCopyCrossing.targetTable (w s) (FrontCopyReplay.decode encounter) u 18 15 i j =
        some (SourceEventCells.pairs [[if i then .arg else .fn]] (if j then [[.arg]] else leftUses s))) ∧
      SpreadCopyCrossing.answerAt site source ⟨moves s,[],[]⟩ = (if s = .erased then none else some false) ∧
      ∀ ann, SpreadCopyPairingSpec.query ann (fun _ => ⟨moves s,[],[]⟩) encounter 18 15 = some false := by
  obtain ⟨u,_,legal,cells,_⟩ := SpreadCopyCrossing.observed closed reached found (w s)
  have rs (i : Bool) : rows (w s) i = [[if i then .arg else .fn]] := by cases s <;> cases i <;> decide +kernel
  have cs (j : Bool) : cols (w s) j = (if j then [[.arg]] else leftUses s) := by cases s <;> cases j <;> decide +kernel
  exact ⟨u,legal,fun i j => by rw [cells,rs,cs],by cases s <;> decide +kernel,
    fun _ => (SpreadCopyPairingSpec.query_iff closed reached).mpr (.inr ⟨rfl,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩)⟩

end S8S10.PortOrigin.SpreadCopyColumnExample
