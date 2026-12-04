import S8S10.SpreadCopyPairingSpec
import S8S10.SourceHistoryContext

namespace S8S10.PortOrigin.SpreadCopyOmega

open ReferenceExamples (omega)
open FrontCopyFanHistory (compareRequests)

theorem no_nf (v : Term) : ¬ omega.NormalFormOf v := by
  rintro ⟨reduces,normal⟩
  obtain rfl := SourceHistoryContext.omega_reduces reduces
  contradiction

private def start := refInit (fun _ => true) omega
private def script : List PortOrigin.Trace.Move := [⟨2,1,.lam,.app⟩,⟨5,4,.lam,.dupNeg⟩,⟨8,3,.lam,.app⟩]
def encounter := PortOrigin.Trace.runScript start script
theorem reached (o : Oracle) : Schedule.Steps (RefStep o) 3 start encounter :=
  PortOrigin.Trace.script_reachable o start script (by decide +kernel)

def site := (SpreadCopyCrossing.locate encounter 10 7).get (by decide +kernel)
theorem hit : SpreadCopyCrossing.locate encounter 10 7 = some site := (Option.some_get _).symm
private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- On a closed term without a beta normal form, the old partial oracles
    missed this reachable pair. All four current binder/occurrence pairs
    can be read after just the root source beta. -/
theorem first_comm :
    ForkChainSpec.query HistoryOracle.witness encounter 10 7 = none ∧
    NestedSpreadTable.query encounter 10 7 = none ∧ SpreadCopyMeeting.query encounter 10 7 = none ∧
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial omega) [] = some u ∧
      (∀ i j, SpreadCopyCrossing.read (FrontCopyReplay.decode encounter) site u 10 7 i j =
        some [([if i then .arg else .fn],[if j then .arg else .fn])]) ∧
      SpreadCopyCrossing.answerAt site omega ⟨[],[],[]⟩ = some false ∧
      ∀ ann comm, NestedSpreadReplay.Crosses encounter 10 7 false
        (fun fallback s i j => (SpreadCopyPairingSpec.query ann comm s i j).getD (fallback s i j)) := by
  obtain ⟨u,fire,cells,_⟩ := SpreadCopyCrossing.source_cells closed (reached compareRequests) hit
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,u,?_,?_,by decide +kernel,
    fun _ _ => SpreadCopyPairingSpec.cross_query closed (reached compareRequests)
      ((SpreadCopyPairingSpec.query_iff closed (reached compareRequests)).mpr (.inr ⟨rfl,Option.isSome_iff_exists.mpr ⟨_,hit⟩⟩))⟩
  · simpa only [show site.cut = [] from by decide +kernel] using fire
  · intro i j
    rw [SpreadCopyCrossing.physical_table closed (reached compareRequests) hit,cells]
    cases i <;> cases j <;> decide +kernel

/-- Two native steps on from this encounter, a positive fan propagated
    through APP is active against an earlier negative body front. The
    four lookups listed below have no answer there. -/
theorem next_gap : ∃ r, Schedule.Steps (RefStep compareRequests) 2 encounter r ∧
    HistoryOracle.LiveFan r 19 11 ∧ SpreadCopyOrigins.atNode r 19 .dupPos = none ∧
    ForkChainSpec.query HistoryOracle.witness r 19 11 = none ∧ NestedSpreadTable.query r 19 11 = none ∧
    SpreadCopyMeeting.query r 19 11 = none ∧ SpreadCopyCrossing.query r 19 11 = none := by
  let s := (ReferenceDriver.next compareRequests encounter).get (by decide +kernel)
  let r := (ReferenceDriver.next compareRequests s).get (by decide +kernel)
  refine ⟨r,.cons (ReferenceDriver.next_step (Option.some_get _).symm)
    (.cons (ReferenceDriver.next_step (Option.some_get _).symm) .nil),?_⟩
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  decide +kernel

end S8S10.PortOrigin.SpreadCopyOmega
