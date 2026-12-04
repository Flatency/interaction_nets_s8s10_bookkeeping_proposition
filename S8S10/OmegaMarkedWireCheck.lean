import S8S10.LampingMarkedWireCheck
import S8S10.SpreadCopyOmega

namespace S8S10.PortOrigin.OmegaMarkedWireCheck

open Lamping Graph AG
open Source (Addr)
open Development (Mark)
open ReferenceExamples (omega)
open SpreadCopyOmega (encounter)
open FiniteSourceHistory (run initial)
open LampingBindingLoss (Recorded Aligned checkpoint Legal Move)
open LampingMarkedWireCheck (Checked Entry)
open LampingResidualCutReader (combined)
open LampingProjection (encode)
open SourceMarkWords (address? code)

private abbrev place : Placement := fun _ => true
private def key := (ProducerBindingTransport.key encounter 10 7).get (by decide +kernel)
private def net := encounter.initialNet
private def st := (LampingRebasedHistory.resume omega [] [] net key).get (by decide +kernel)
private def closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
private def image := (run (initial omega) [[]]).get (by decide +kernel)

def side (i : Bool) : Branch := if i then .arg else .fn
def use (i j : Bool) : Addr := [side i,.body,side j]
def owner (i : Bool) : Addr := [side i]
def variableMark (i j : Bool) : Mark := ⟨[.arg,.body,side j],[[.fn,.body,side i]]⟩
def binderMark (i : Bool) : Mark := ⟨[.arg],[[.fn,.body,side i]]⟩
def rows : FanJointWitness.Cells := fun i j => some [(variableMark i j,binderMark i)]

private theorem positions (i j : Bool) :
    address? image (code (variableMark i j)) = some (use i j) ∧
    address? image (code (binderMark i)) = some (owner i) := by
  cases i <;> cases j <;> decide +kernel

private theorem report : combined omega encounter 10 7 [[]] rows := by
  left; left
  refine ⟨key,[],[],st,[],[],st.cells net key,omega,false,image,(Option.some_get _).symm,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨_,.nil _,.nil _,rfl⟩
  · exact .producers (Option.some_get _).symm (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact (Option.some_get _).symm
  · decide +kernel
  · funext i j
    cases i <;> cases j <;> decide +kernel

/-- Entire report, including mark pairs, transports by its two producers.
    COMM here follows from the four cells of this report. -/
theorem same_report (pre : Schedule.Steps (RefStep o) k (refInit place omega) r)
    (same : ProducerBindingTransport.Same encounter 10 7 r p n) :
    combined omega r p n [[]] rows ∧ SourceTableSemantics.Justifies combined omega r p n false := by
  have transfer := LampingResidualCutReader.same_tables (SpreadCopyOmega.reached o) pre same
  have view := transfer ▸ report
  exact ⟨view,⟨_,_,view,by decide +kernel⟩⟩

/-- All four variables can be tested on one actual Lamping continuation.
    Swapping the two lambda copies changes the answer despite their shared
    source occurrence. The quantifier includes both empty and nonempty continuations. -/
theorem probe (pre : Schedule.Steps (RefStep o) k (refInit place omega) r)
    (same : ProducerBindingTransport.Same encounter 10 7 r p n) :
    ∃ (g : ActualNet (Boundary (encode omega))) (u : Term),
      GraphReachable (ActualNet.initial (encode omega)) g ∧ Matches g.net (.inl ()) (encode u) ∧
      ∀ path : List (Move (Boundary (encode omega))), Legal g path →
        ∃ frames : List (LampingBindingLoss.Frame (Boundary (encode omega))),
          LampingBindingLoss.moves frames = path ∧ Aligned g (.inl ()) (checkpoint u) frames ∧
          ∀ i j candidate, Recorded (.inl ()) [(use i j,candidate)] g (checkpoint u) frames ↔ candidate = owner i := by
  have read := (same_report pre same).1
  obtain ⟨s,g,u,ran,reach,mat,all⟩ := (LampingMarkedWireCheck.checked closed read).probe closed
  obtain rfl : image = s := Option.some.inj ((Option.some_get _).trans ran)
  refine ⟨g,u,reach,mat,fun path legal => ?_⟩
  obtain ⟨fs,moves,aligned,ports⟩ := all path legal
  refine ⟨fs,moves,aligned,?_⟩
  intro i j candidate
  have atPort : Entry rows i j (variableMark i j,binderMark i) := ⟨_,rfl,.head _⟩
  obtain ⟨v,b,x,y,test⟩ := ports atPort
  cases Option.some.inj (x.symm.trans (positions i j).1)
  cases Option.some.inj (y.symm.trans (positions i j).2)
  exact test candidate

/-- Replacing one reported owner by its other dynamic copy fails the general
    certificate for every graph. Both proposed marks still name real nodes. -/
theorem cannot_swap (i j : Bool) {bad : FanJointWitness.Cells}
    (atPort : Entry bad i j (variableMark i j,binderMark (!i))) : ¬ Checked omega [[]] bad := by
  rintro ⟨s,_,_,ran,_,_,ports⟩
  obtain rfl : image = s := Option.some.inj ((Option.some_get _).trans ran)
  obtain ⟨v,b,x,y,bound,_⟩ := ports atPort
  cases Option.some.inj (x.symm.trans (positions i j).1)
  cases Option.some.inj (y.symm.trans (positions (!i) j).2)
  have no : Source.binderAt image.erase (use i j) ≠ some (owner (!i)) := by cases i <;> cases j <;> decide +kernel
  exact no bound

theorem live_example : (∀ v, ¬ omega.NormalFormOf v) ∧ HistoryOracle.LiveFan encounter 10 7 ∧
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires combined omega) fs (refInit place omega) encounter ∧
      fs.length = 3 ∧ combined omega encounter 10 7 [[]] rows := by
  have pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) 3 (refInit place omega) encounter :=
    SpreadCopyOmega.reached _
  obtain ⟨fs,path,length⟩ := pre.labels
  have hist := FixedReference.past_of_trace path
  have paired : TraceSourceJoin.contacts [] fs = [] := by
    have eq : encounter.past = fs.reverse := by simpa [refInit] using hist
    have empty : (TraceSourceJoin.contacts [] encounter.past.reverse).isEmpty = true := by decide +kernel
    have known := List.isEmpty_iff.mp empty
    simpa [eq] using known
  exact ⟨SpreadCopyOmega.no_nf,by decide +kernel,fs,SourceTableSemantics.realize path (by
    intro c mem
    simp [refInit,paired] at mem),length,report⟩

end S8S10.PortOrigin.OmegaMarkedWireCheck
