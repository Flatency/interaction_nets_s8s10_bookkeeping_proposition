import S8S10.VisibleReferenceExamples
import S8S10.ThreeCallsTerminal

namespace S8S10.PortOrigin.ThreeCallsSecondContact

open Schedule (Steps Trace)
open ThreeCallsIncidence (term place seed site pos frames restored)
open SourceTableSemantics (Justifies Fires)
open FrontCopyFanHistory (compareRequests)
open GroupedIncidenceReport (extended)
open FiniteVisibleReference (Test holds Suites)
open FiniteReferenceSites (Site Assignment)
open VisibleTerminalReference (Mode)

private def head (e : Bool) : PortOrigin.Trace.Move := ⟨pos e,11,.dupPos,.dupNeg⟩
private def copy (e : Bool) : PortOrigin.Trace.Move := ⟨if e then 13 else 17,8,.lam,.dupNeg⟩
def once (e : Bool) := NativeCoverageTree.next compareRequests (site e) (head e)
def endpoint (e : Bool) := NativeCoverageTree.next compareRequests (once e) (copy e)
def positive (e : Bool) := if e then 22 else 26
def negative (e : Bool) := if e then 17 else 21
private def frame (r : RefState) (m : PortOrigin.Trace.Move) := frameOf compareRequests r m.i m.j m.a m.b
def path (e : Bool) := frames e ++ [frame (site e) (head e),frame (once e) (copy e)]
def first (e : Bool) : SourceHistoryJoin.Contact := ⟨site e,pos e,11,false⟩

theorem native (e : Bool) : Trace (RefFire compareRequests) (path e) (seed e) (endpoint e) := by
  have headActive : head e ∈ First.moves (site e).net := (First.mem_moves ..).mpr (ThreeCallsIncidence.waiting e)
  have copyActive : copy e ∈ First.moves (once e).net := by cases e <;> decide +kernel
  exact (ThreeCallsIncidence.native e).append (.cons (NativeCoverageTree.next_fire headActive)
    (.cons (NativeCoverageTree.next_fire copyActive) .nil))

theorem prefix_info (e : Bool) :
    (path e).length = (if e then 4 else 6) ∧ TraceSourceJoin.contacts [] (path e) = [first e] := by
  cases e <;> exact ⟨rfl,rfl⟩

theorem strict (e : Bool) : Trace (Fires extended term) (path e) (seed e) (endpoint e) := by
  apply SourceTableSemantics.realize (native e)
  intro c mem
  change c ∈ TraceSourceJoin.contacts [] (path e) at mem
  obtain rfl := List.mem_singleton.mp ((prefix_info e).2 ▸ mem)
  exact ((restored e).1 false).mpr rfl

theorem waiting (e : Bool) : HistoryOracle.LiveFan (endpoint e) (positive e) (negative e) := by
  cases e <;> decide +kernel

private def pair (e : Bool) := (ProducerBindingTransport.key (endpoint e) (positive e) (negative e)).get
  (by cases e <;> decide +kernel)

theorem missing (e : Bool) : GroupedIncidenceReport.MissingPin (endpoint e) (positive e) (negative e) := by
  have name : ProducerBindingTransport.key (endpoint e) (positive e) (negative e) = some (pair e) := (Option.some_get _).symm
  refine ⟨⟨pair e,name,?_,?_⟩,pair e,name,?_⟩ <;> cases e <;> decide +kernel

theorem no_report (e : Bool) : ¬ extended t (endpoint e) (positive e) (negative e) ps out := by
  have noMeet : SpreadCopyMeeting.locate (endpoint e) (positive e) (negative e) = none := by cases e <;> rfl
  have noCross : SpreadCopyCrossing.locate (endpoint e) (positive e) (negative e) = none := by cases e <;> rfl
  intro read
  obtain ⟨w,u,located,rest⟩ := (GroupedIncidenceReport.at_gap (missing e)).mp read
  simp [GroupedIncidenceReport.Located,noMeet,noCross] at located

theorem no_decision (e : Bool) : ¬ Justifies extended t (endpoint e) (positive e) (negative e) d :=
  fun ⟨_,_,report,_⟩ => no_report e report

/-- Even a total oracle required to justify only choices on its own runs
    cannot avoid these two sites by picking a different initial patch. -/
theorem no_selector {P : SourceDecisionView.Inputs} (input : P (place e) term) :
    ¬ ∃ o, ReachableSourceReference.Admitted extended P o := by
  rintro ⟨o,within⟩
  have actual := OmegaEagerReaderGap.replay_forced within input (native e) .nil (by
    intro c mem d why
    change c ∈ TraceSourceJoin.contacts [] (path e) at mem
    obtain rfl := List.mem_singleton.mp ((prefix_info e).2 ▸ mem)
    exact ((restored e).1 d).mp why)
  exact no_decision e (ReachableSourceReference.admitted_iff.mp within input actual.steps (waiting e))

def second (view : RefState → V) (e : Bool) : Test view :=
  .live ThreeCallsIncidence.closed (LampingReferenceTraces.forget (native e)) (waiting e)

/-- The prefix of the second test is accepted exactly if the first fan
    chose COMM. Because there is no report at the second fan, a finite
    table passing this test alone would have to reject that prefix. -/
theorem second_iff (view : RefState → V) (mode : Mode) (fuel : Term → Nat) (f : Assignment) (e : Bool) :
    holds mode extended fuel (second view e) f ↔ f (site e,pos e,11) = true := by
  have empty : ¬ mode.allows extended term (endpoint e) (positive e) (negative e) (f (endpoint e,positive e,negative e)) := by
    cases mode with
    | admitted => exact no_decision e
    | exact => exact fun all => no_decision e ((all _).mpr rfl)
  change (LampingReferenceTraces.Accepts _ (TraceSourceJoin.contacts [] (path e)) → _) ↔ _
  rw [(prefix_info e).2]
  simp [LampingReferenceTraces.Accepts,first,FiniteReferenceSites.oracle,empty]

/-- A concrete two-test obstruction independent of the observer, time
    allowance, and vocabulary of the proposed reference keys. -/
theorem two_tests (view : RefState → V) (mode : Mode) (fuel : Term → Nat) (f : Assignment) (e : Bool) :
    ¬ FiniteBooleanConstraints.Satisfies (holds mode extended fuel)
      [VisibleReferenceExamples.firstThree view e,second view e] f := by
  intro suite
  have comm := (VisibleReferenceExamples.three_calls view mode fuel f e).mp (suite _ (.head _))
  have ann := (second_iff view mode fuel f e).mp (suite _ (.tail _ (.head _)))
  simp [comm] at ann

theorem no_suites (view : RefState → V) (mode : Mode) (key : Site → K) : ¬ Suites mode extended key view := by
  rintro ⟨fuel,all⟩
  obtain ⟨yes,h⟩ := all [VisibleReferenceExamples.firstThree view false,second view false]
  exact two_tests view mode fuel _ false h

end S8S10.PortOrigin.ThreeCallsSecondContact
