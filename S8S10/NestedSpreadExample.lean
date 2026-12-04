import S8S10.NestedSpreadReplay
import S8S10.NestedSpreadSpec

namespace S8S10.PortOrigin.NestedSpreadExample

open FrontCopyFanHistory (compareRequests)
open Schedule (Steps)
open NestedSpreadRecognition (locate)
open Source (Addr)

/-- (λx. (x (x x)) x) K has a balanced 2+2 root fork. -/
def source : Term :=
  .app (.lam (.app (.app (.var 0) (.app (.var 0) (.var 0))) (.var 0))) NestedSpreadRecognition.projection

def start := refInit NestedProjectionMeeting.eager source

private def advance : Nat → RefState → Option RefState
  | 0,r => some r
  | k+1,r => (ReferenceDriver.next compareRequests r).bind (advance k)

private theorem advance_sound (h : advance k s = some r) : Steps (RefStep compareRequests) k s r := by
  induction k generalizing s with
  | zero => cases h; exact .nil
  | succ k ih =>
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp h
    exact .cons (ReferenceDriver.next_step one) (ih rest)

def encounter := (advance 10 start).get (by decide +kernel)
theorem reached : Steps (RefStep compareRequests) 10 start encounter :=
  advance_sound (Option.some_get _).symm

def site := (locate encounter 14 27).get (by decide +kernel)
theorem found : locate encounter 14 27 = some site := (Option.some_get _).symm

private theorem closed : source.Closed := by simp [source,NestedSpreadRecognition.projection,Term.Closed,Term.Scoped]

/-- The former lookup has a gap here. Each diagonal cell has two distinct
    actual bound occurrences, whereas both off-diagonal cells are empty. -/
theorem four_uses :
    source ≠ NestedProjectionMeeting.source ∧
    ForkChainSpec.query HistoryOracle.witness encounter 14 27 = none ∧
    NestedSpreadTable.query encounter 14 27 = some true ∧
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial source) site.cut = some u ∧
      ∀ i j, NestedSpreadTable.physicalTable encounter u site.cut 14 27 i j =
        some (if i = j then (if i then [[.fn,.arg,.arg],[.arg]] else [[.fn,.fn],[.fn,.arg,.fn]]) else []) := by
  obtain ⟨u,fire,cells,_⟩ := NestedSpreadTable.source_cells closed reached found
  refine ⟨by decide,by decide +kernel,NestedSpreadTable.answer closed reached found,u,fire,?_⟩
  intro i j
  rw [NestedSpreadTable.physical_table closed reached found,cells]
  cases i <;> cases j <;> decide +kernel

end S8S10.PortOrigin.NestedSpreadExample
