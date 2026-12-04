import S8S10.MixedGroupedCounterexample
import S8S10.GroupedRegression

namespace S8S10.PortOrigin.MixedLateBinding

open Branch (body fn arg)
open Source (Addr)
open MixedGroupedCounterexample (source placement script nf)
open GroupedRequestMachine (init erase machine)
open GroupedThreeUseRuns (replay replay_trace trace_physical)
open GroupedRegression (label atPort)
open GroupedRequestOrigins (History)
open Development (Marked Mark)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def input := init placement source
private def result (n : Nat) := replay input (script.take n)
private theorem hit : (result 47).isSome := by decide +kernel
def meeting := ((result 47).get hit).2

theorem reachable : ∃ cs, Schedule.Trace (Fire machine) cs (graphOf input) (graphOf meeting) ∧ cs.length = 47 :=
  ⟨_,trace_physical (replay_trace (Option.some_get hit).symm).1,(replay_trace (Option.some_get hit).symm).2⟩

private def snap (n : Nat) := ((result n).map Prod.snd).getD input

/-- The negative participant is slot 1 of COMM; the positive is slot 2
    of the LAM spread that copied the other row from the same COMM. -/
theorem producing_steps :
    script[38]? = some (76,57) ∧ (snap 38).nextId = 81 ∧
    (GroupedThreeUseRuns.fireAt (snap 38) 76 57).any (fun r => r.1.commit == some (actionOf .dupPos .dupNeg false)) ∧
    script[41]? = some (75,81) ∧ (snap 41).nextId = 91 ∧
    (GroupedThreeUseRuns.fireAt (snap 41) 75 81).any (fun r => r.1.commit == some (actionOf .lam .dupNeg false)) ∧
    script[47]? = some (93,82) := by decide +kernel

theorem boundary :
    Readback.mate (erase meeting) (.port 93 0) = some (.port 82 0) ∧
    [1,2].map (fun k => Readback.mate (erase meeting) (.port 93 k)) = [some (.port 99 0),some (.port 96 0)] ∧
    [1,2].map (fun k => Readback.mate (erase meeting) (.port 82 k)) = [some (.port 89 0),some (.port 86 0)] := by
  decide +kernel

private def outerD : Addr := [body,fn,fn]
private def innerD : Addr := [body,fn,arg,arg]
private def useAt (d : Addr) (side : Bool) : Addr := d ++ [body,if side then arg else fn]
private def binderOrigin : Addr := [body,fn,arg,fn,body,body]
private def variableOrigin : Addr := binderOrigin ++ [body,arg,arg]

theorem grouped_keys (id : Nat) (live : id = 93 ∨ id = 82) :
    GroupedStackOrder.keyAt meeting id =
      some (.copy (.source outerD) [useAt outerD true] (.source innerD),useAt innerD true) := by
  rcases live with rfl | rfl <;> decide +kernel

private def portMark (p : Lineage.Port) := Lineage.inserted p.request p.target

/-- These are the original B binder and the five copy addresses recorded
    on each of the two positive binder ports. -/
def positiveMark (i : Bool) : Mark :=
  ⟨binderOrigin,[useAt outerD true,useAt innerD i,useAt outerD false,useAt innerD true,useAt outerD true]⟩

theorem positive_marks (i : Bool) :
    (atPort meeting 93 i).map (List.map fun p => (p.side,portMark p)) =
      some [(.binder,positiveMark i)] := by cases i <;> decide +kernel

theorem negative_has_no_anchor :
    ∃ q, label meeting 82 = some (.front q none) ∧ ∀ j, atPort meeting 82 j = none := by
  refine ⟨⟨.copy (.source outerD) [useAt outerD true] (.source innerD),
    useAt innerD true,⟨[useAt innerD false],[useAt innerD true]⟩⟩,by decide +kernel,?_⟩
  intro j
  cases j <;> decide +kernel

/-- The negative front already lacked a lambda anchor when it came out
    of a LAPP spread. Both rows of the later COMM inherit that front. -/
theorem negative_front_birth :
    script[26]? = some (17,50) ∧ (snap 26).nextId = 55 ∧
    (GroupedThreeUseRuns.fireAt (snap 26) 17 50).any
      (fun r => r.1.commit == some (actionOf .lapp .dupNeg false)) ∧
    label (snap 27) 57 = label (snap 38) 57 ∧
    label (snap 38) 57 = label (snap 39) 81 ∧
    label (snap 38) 57 = label (snap 39) 82 ∧ label (snap 39) 82 = label meeting 82 := by
  decide +kernel

/-- The grouped lambda-anchor observer cannot fill even one cell for
    this real meeting, independently of which source history was saved. -/
theorem undefined_table (saved : List Marked) (i j : Bool) :
    GroupedPhysicalObservation.table meeting source saved 93 82 i j = none := by
  have p : meeting.nodes.lookup 93 = some (.core .dupPos (label meeting 93)) := by decide +kernel
  have n : meeting.nodes.lookup 82 = some (.core .dupNeg (label meeting 82)) := by decide +kernel
  simp only [GroupedPhysicalObservation.table,p,n]
  have missing : GroupedRequestOrigins.Label.ports (label meeting 82) j = none :=
    negative_has_no_anchor.choose_spec.2 j
  cases GroupedRequestOrigins.Label.ports (label meeting 93) i <;> simp [missing]

/-- A finite inside-out beta development, in current-term addresses. -/
def moves : List Addr := [
  [body,fn,arg],[body,fn,arg,body,body],[body,fn],[body,fn],[body,fn,body,arg],
  [body,fn,body,fn],[body,fn,body],[body],[body,arg,arg,body,arg],[body,arg,arg,body,fn],
  [body,arg],[body,fn,arg,body,arg],[body,fn,arg,body,fn],[body,fn]]

private def development := FiniteSourceHistory.run (Development.run source []) moves
private theorem legal : development.isSome := by decide +kernel
def marked := development.get legal

theorem source_development : FiniteSourceHistory.run (Development.run source []) moves = some marked ∧
    marked.erase = nf := ⟨(Option.some_get legal).symm,by decide +kernel⟩

def binderPath (row : Bool) : Addr := [body,if row then arg else fn,arg]
def varPath (row col : Bool) : Addr := binderPath row ++ [body,if col then arg else fn,arg]

/-- Both inner binders in the independent source development are copies
    of B's innermost lambda. Each binds two copies of its original x.
    Here a column is a syntax position inside that lambda's body. -/
theorem source_cells (row col : Bool) :
    (RepeatedSource.markAt marked (binderPath row)).map Mark.origin = some binderOrigin ∧
    (RepeatedSource.markAt marked (varPath row col)).map Mark.origin = some variableOrigin ∧
    Source.binderAt source variableOrigin = some binderOrigin ∧
    Source.binderAt marked.erase (varPath row col) = some (binderPath row) ∧
    Source.binderAt marked.erase (varPath row col) ≠ some (binderPath (!row)) := by
  cases row <;> cases col <;> decide +kernel

theorem distinct_binders :
    RepeatedSource.markAt marked (binderPath false) ≠ RepeatedSource.markAt marked (binderPath true) := by
  decide +kernel

/-- For this particular legal expansion the physical positive port's
    five-address history is absent even as a contiguous segment of
    either surviving lambda's mark. -/
theorem missing_segment (i row : Bool) :
    (RepeatedSource.markAt marked (binderPath row)).map
      (fun m => Qualified.hasSegment (positiveMark i).copies m.copies) = some false := by
  cases i <;> cases row <;> decide +kernel

end S8S10.PortOrigin.MixedLateBinding
