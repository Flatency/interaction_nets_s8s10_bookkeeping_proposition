import S8S10.SpreadCopyCrossSchedule
import S8S10.SpreadCopyRectangleHistory
import S8S10.RepeatedBinderRuns

namespace S8S10.PortOrigin.RepeatedSpreadCrossing

open HistoryOracle.RepeatedBinderRuns (meeting positive)
open SpreadCopyCrossing (locate Names)
open RepeatedTrace (placement)
open RepeatedSource (source)

private theorem closed : source.Closed :=
  (no_unresolved_iff_closed placement _).mp (by decide +kernel)

theorem reached (b : Bool) (o : Oracle) : Schedule.Steps (RefStep o) 8 (refInit placement source) (meeting b) := by
  cases b
  · exact RepeatedTrace.canonical_reachable o
  · exact RepeatedTrace.alternate_reachable o

private theorem present (b : Bool) : (locate (meeting b) (positive b) 15).isSome := by cases b <;> decide +kernel
def site (b : Bool) := (locate (meeting b) (positive b) 15).get (present b)
theorem found (b : Bool) : locate (meeting b) (positive b) 15 = some (site b) := (Option.some_get _).symm

def address : SpreadCopyCrossing.Address := ⟨[],[.body,.fn],[],[]⟩
theorem named (b : Bool) : Names placement source (site b) address := by
  refine ⟨?_,?_,?_,[],rfl,?_,?_⟩ <;> cases b <;> decide +kernel

/-- Either of the two original schedules, and any other prefix carrying
    the same source address, read identical ordered four-port witnesses. -/
theorem any_prefix (pre : Schedule.Steps (RefStep o) k (refInit placement source) r)
    (hit : locate r p n = some m) (same : Names placement source m address) (b : Bool) :
    ∃ u, FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some u ∧
      SpreadCopyCrossing.read (FrontCopyReplay.decode r) m u p n =
        SpreadCopyCrossing.read (FrontCopyReplay.decode (meeting b)) (site b) u (positive b) 15 ∧
      BindingChoice.select (SpreadCopyCrossing.read (FrontCopyReplay.decode r) m u p n) = some false := by
  obtain ⟨u,fire,_,bit⟩ := SpreadCopyCrossing.source_cells closed pre hit
  exact ⟨u,by simpa only [same.1,address] using fire,SpreadCopyCrossing.across closed pre (reached b o) hit (found b) same (named b) u,
    (SpreadCopyCrossing.physical_table closed pre hit u).symm ▸ bit⟩

end S8S10.PortOrigin.RepeatedSpreadCrossing
