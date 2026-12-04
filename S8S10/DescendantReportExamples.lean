import S8S10.DescendantWindowSpec
import S8S10.RepeatedPortDescendants
import S8S10.RepeatedRecognitionWitness
import S8S10.HistoryWireExample

namespace S8S10.PortOrigin.DescendantReportExamples

open Source (Addr)
open Development (Mark)
open FiniteSourceHistory (run initial)
open VariablePortReference (Ports observe? owner)
open CheckpointPortDescendants (entries)
open RepeatedSource (innerAfter afterInner₀)
open RepeatedPortDescendants (leaf lam)

/-- All four arms select the two distinct lexical uses in the argument of
    (λf.f f) (λz.(λx.x) z). This fixture tests the source observation. -/
def z : Mark := ⟨HistoryWireExample.z,[]⟩
def original : Ports := ⟨⟨[z],[HistoryWireExample.x]⟩,⟨[z],[HistoryWireExample.x]⟩⟩
def base := initial HistoryWireExample.term
def old := VariablePortReference.observe original base

private theorem equal_rows {a : Option FanJointWitness.Cells} {rs : FanJointWitness.Cells}
    (ok : a.isSome = true) (h : ∀ i j, (a.bind fun rows => rows i j) = rs i j) : a = some rs := by
  cases a with
  | none => cases ok
  | some s => exact congrArg some (funext fun i => funext (h i))

theorem copied_twice :
    run base [[]] = some HistoryWireExample.mid ∧ observe? original base = some old ∧
    observe? original HistoryWireExample.mid = none ∧
    DescendantPortReport.read original base [[]] = some old ∧
    entries base [[]] z ⟨[.arg],[]⟩ =
      some [([.fn,.body,.arg],[.fn]),([.arg,.body,.arg],[.arg])] ∧
    entries base [[]] HistoryWireExample.x ⟨[.arg,.body,.fn],[]⟩ =
      some [([.fn,.body,.fn,.body],[.fn,.body,.fn]),([.arg,.body,.fn,.body],[.arg,.body,.fn])] := by
  exact ⟨rfl,rfl,rfl,equal_rows rfl (fun i j => by cases i <;> cases j <;> rfl),rfl,rfl⟩

def a := innerAfter false
def b := innerAfter true
def rest_ := [b,a]
def last_ := (run afterInner₀ rest_).get (by decide)
def arms (call : Bool) : Ports :=
  ⟨⟨[leaf call false],[leaf call true]⟩,⟨[leaf call false],[leaf call true]⟩⟩

/-- First contract the independent copy at b (nonlinear), then the I I at
    a. The right variable survives with a new word; the left one is gone. -/
theorem loss :
    run RepeatedSource.initial [[],a,b,a] = some afterInner₀ ∧ run afterInner₀ rest_ = some last_ ∧
    (∀ j, owner last_ (leaf false j) = none) ∧
    DescendantPortReport.read (arms false) afterInner₀ [b] =
      some (VariablePortReference.observe (arms false) afterInner₀) ∧
    DescendantPortReport.read (arms false) afterInner₀ rest_ = none := by
  exact ⟨rfl,rfl,fun j => by cases j <;> rfl,equal_rows rfl (fun i j => by cases i <;> cases j <;> rfl),rfl⟩

/-- Read actual fan sockets from the two real native schedules, in either
    order. The only continuing wire is the right one of the first call. -/
theorem native_after_loss (left right i j : Bool) :
    RepeatedPortDescendants.read afterInner₀ rest_ (RepeatedMeetings.endpoint left).ref
      (RepeatedMeetings.endpoint right).ref (RepeatedMeetings.pos left false) (RepeatedMeetings.neg right false) i j =
      some (if i && j then [(a ++ [.body],a)] else []) := by
  rw [RepeatedPortDescendants.decoded (RepeatedMeetings.reachable left) (RepeatedRecognition.original_exposes left false)
    (RepeatedMeetings.reachable right) (RepeatedRecognition.original_exposes right false)]
  cases i <;> cases j <;> rfl

end S8S10.PortOrigin.DescendantReportExamples
