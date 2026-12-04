import S8S10.InitialBinderCutSupport
import S8S10.ReturnGroupedCutWires
import S8S10.ReturnCoverageSpec

namespace S8S10.PortOrigin.InitialCutDecision

open FiniteSourceHistory (initial step)
open LampingCommonCut (Ports)
open LampingBinderCut (Window)
open ProducerBindingTransport (Key)
open SourceReportSchedules (Selects)

/-- A common cut is already an actual source beta. The check does not
    require a normal form or a bound on source execution. -/
theorem fires (ports : Ports) (cut : ports.commonCut t = some c) : ∃ u, step (initial t) c = some u := by
  obtain ⟨_,_,redex⟩ := (LampingSocketAccess.cut_lexical (((ReturnCutExposure.common_iff ports).mp cut false).1)).1
  exact CompiledForkBeta.step_here ((CompiledForkBeta.initial_subtree t c).trans (congrArg _ redex))

/-- Both roles use only original syntax and the recovered producer sockets.
    A successful cut check guarantees the corresponding source beta exists. -/
def query (t : Term) (g : Net Tag) (k : Key) : Option Bool := do
  let w ← LampingBinderCut.window g k
  let _ ← w.pins.commonCut t
  match w.positive with
  | .subtree => ReturnGroupedCutWires.select t w.pins.pos.get w.pins.neg.get
  | .binder => InitialBinderCutSupport.select t w.pins.pos.get w.pins.neg.get

theorem exact_query (ct : t.Closed) : query t g k = BinderAndSubtreeReports.subtree t g k := by
  cases h : LampingBinderCut.window g k with
  | none => simp [query,BinderAndSubtreeReports.subtree,InputGraphSocketBindings.exposure,h]
  | some w =>
    cases found : w.pins.commonCut t with
    | none => simp [query,BinderAndSubtreeReports.subtree,InputGraphSocketBindings.exposure,h,found]
    | some c =>
      obtain ⟨u,atU⟩ := fires _ found
      have cuts := (ReturnCutExposure.common_iff w.pins).mp found
      cases role : w.positive with
      | binder =>
        simpa [query,BinderAndSubtreeReports.subtree,InputGraphSocketBindings.exposure,h,found,atU,role] using
          InitialBinderCutSupport.select_eq w role found atU
      | subtree =>
        have eq : w.rows t u = w.pins.rows t u := by funext i j; simp only [LampingBinderCut.Window.rows,role]
        simpa [query,BinderAndSubtreeReports.subtree,InputGraphSocketBindings.exposure,h,found,atU,role,eq,
          LampingCommonCut.Ports.rows] using
            ReturnGroupedCutWires.select_eq ct w.pins.pos.get w.pins.neg.get (fun i => (cuts i).1)
              (fun j => (cuts j).2) atU

theorem selects_iff (ct : t.Closed) : Selects InputGraphSocketBindings.computed t g k d ↔ query t g k = some d := by
  rw [exact_query ct]
  exact InputGraphSocketBindings.selects_iff ct

end S8S10.PortOrigin.InitialCutDecision
