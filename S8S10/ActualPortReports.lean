import S8S10.PortHistoryGraphWindows
import S8S10.GeneralPortSnapshots
import S8S10.ReportUnionTrace

namespace S8S10.PortOrigin.ActualPortReports

open Lamping
open LampingReferenceFactor (GraphFor)
open PortHistory (Decoder Plan History Table sourceRead)
open LampingPortContinuation (Point script)
open PortHistoryGraphWindows (Visits Reading)
open SourceReportSchedules (Reports Selects)
open PositiveReportSupport (OffDiagonal confirmed)
open GeneralPortSnapshots (atState)
open LampingProjection (AccessBinds)

/-- Query each window on an actual reachable graph. No binding is read
    from a hypothetical graph at an arbitrary incomplete family prefix. -/
def raw (D : Decoder) : Reports := fun t g k xs w =>
  ∃ q, D g k = some q ∧ ∃ (G : GraphFor t) (v : Visits t q G) (a : Lambda.Labelled.LTerm)
    (x : Lambda.ParallelHistory (LampingPortContinuation.start t).erase a.erase) (ps : List Source.Addr) (s : Development.Marked) (h : History t q ps s) (tab : Table),
    script x = xs ∧ Reading v a x h tab ∧ tab.Emits w

theorem to_source (ct : t.Closed) (report : raw D t g k xs w) :
    PortHistorySelection.raw D t g k xs w := by
  obtain ⟨q,dec,G,v,a,x,ps,s,h,tab,rfl,rd,emits⟩ := report
  obtain ⟨idx,_⟩ := rd.point
  subst ps
  exact ⟨q,s,dec,h,rd.exact ct ▸ emits⟩

theorem off_to_source (ct : t.Closed) (cross : OffDiagonal (raw D) t g k) :
    OffDiagonal (PortHistorySelection.raw D) t g k := by
  obtain ⟨ps,w,rep,b⟩ := cross
  exact ⟨ps,w,to_source ct rep,b⟩

/-- Missing source counterevidence can make a restricted reader accept an
    extra ANN. Once the source choice has been confirmed, a positive graph
    witness suffices, including for ANN. -/
theorem confirm (ct : t.Closed) (old : Selects (confirmed (PortHistorySelection.raw D)) t g k d)
    (witness : Selects (raw D) t g k d) : Selects (confirmed (raw D)) t g k d := by
  cases d with
  | false => exact PositiveReportSupport.comm_iff.mpr witness
  | true => exact PositiveReportSupport.ann_iff.mpr ⟨witness,fun bad => (PositiveReportSupport.ann_iff.mp old).2 (off_to_source ct bad)⟩

theorem together (p : Point t G ss a x s) (ct : t.Closed) (q : Plan) :
    ∃ (v : Visits t q G) (ps : List Source.Addr) (h : History t q ps s), Reading v a x h (atState t s q) := by
  induction q with
  | start w =>
    exact ⟨.first w p.projected.graph_trace,_,_,w.same (fun _ _ => p.binds ct) ▸ Reading.first w p.projected.graph_trace p⟩
  | cross q side w ih =>
    obtain ⟨v,ps,h,rd⟩ := ih
    have next_ := Reading.next (y := .nil a.erase) rd side w (.refl G) (.iso (.refl _)) rfl p.erased
    exact ⟨_,_,_,by simpa only [Lambda.ParallelHistory.append_nil,w.same (fun _ _ => p.binds ct),atState] using next_⟩

theorem snapshot (p : Point t G ss a x s) (ct : t.Closed) (q : Plan) (got : D g k = some q) :
    raw D t g k (script x) (atState t s q).visible := by
  obtain ⟨v,ps,h,rd⟩ := together p ct q
  exact ⟨q,got,G,v,a,x,ps,s,h,_,rfl,rd,.inl rfl⟩

end S8S10.PortOrigin.ActualPortReports

