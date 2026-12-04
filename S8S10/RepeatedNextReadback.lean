import S8S10.FirstCommReadback
import S8S10.FirstCommSeed

namespace S8S10.PortOrigin.RepeatedNextReadback

open GroupedReferenceProjection (Framed)
open GroupedRequestMachine (erase)
open FirstCommSeed (raw state)
open SoleFanAncestry (separate)
open BeforeFirstMeeting (noComm noComm_of_separate)
open HistoryOracle.RepeatedBinderRuns (commFrame meeting)

/-- Join the first COMM and the next fan meeting to the actual histories on
    both sides of the ANN. The caller may choose every other redex freely. -/
theorem read_after (alt : Bool) (pre : Schedule.Trace Framed fs (raw alt) g)
    (offBefore : separate fs.reverse = true) (step : Framed g f u)
    (ann : f.action = actionOf .dupPos .dupNeg true) (post : Schedule.Trace Framed hs u h)
    (offAfter : separate hs.reverse = true) :
    let r : RefState := ⟨erase h,hs.reverse ++ f :: (fs.reverse ++ (state alt).past)⟩
    (∀ k, FirstCommReadback.atFuel r k = GroupedKeyedObservation.atFuel (graphOf h) k) ∧
    (∀ v, RetainedRoot.physical (graphOf h) v ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes r v) := by
  obtain ⟨old,_,before,off,comm,hist⟩ := FirstCommSeed.physical_comm alt
  have joined := pre.append (.cons step post)
  have cleanBefore := noComm_of_separate offBefore
  have cleanAfter := noComm_of_separate offAfter
  have clean : noComm (fs ++ f :: hs).reverse = true := by
    simpa [noComm,List.reverse_append,List.reverse_cons,ann,actionOf] using And.intro cleanAfter cleanBefore
  have closed : RepeatedSource.source.Closed :=
    (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  have past : (fs ++ f :: hs).reverse ++ commFrame alt :: old.reverse =
      hs.reverse ++ f :: (fs.reverse ++ (state alt).past) := by
    rw [hist]
    simp [List.reverse_append,List.reverse_cons,List.append_assoc]
    rfl
  exact ⟨fun k => past ▸ FirstCommReadback.finite_read_through_ann closed before (noComm_of_separate off)
      comm rfl joined clean k,
    fun v => past ▸ FirstCommReadback.agreement_through_ann closed before (noComm_of_separate off)
      comm rfl joined clean v⟩

end S8S10.PortOrigin.RepeatedNextReadback
