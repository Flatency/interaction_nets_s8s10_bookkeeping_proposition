import S8S10.SoleFanAncestry
import S8S10.GroupedRefinement
import S8S10.ReachableNodeIds

namespace S8S10.PortOrigin.SoleFanTraceProjection

open GroupedRequestMachine (init erase machine)
open GroupedReferenceProjection (Framed Along FanAgrees)
open SoleFanAncestry (separate)

/-- A successful physical fan/fan step always records a bit. Consequently
    a frame with an empty pairing field can be projected under any oracle. -/
private theorem agrees (step : Framed g f h) (off : f.action.pairing.isNone = true)
    (o : Oracle) (past : List Frame) : FanAgrees o past f := by
  cases step with
  | @fire c u action site pair fired commit =>
    obtain ⟨i,j,ca,cb⟩ := site
    cases ca with
    | manager _ m => exact nomatch m
    | core a p =>
      cases cb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨patch,choice,paid⟩ := Option.bind_eq_some_iff.mp fired
        cases paid
        obtain ⟨bit,_,aux⟩ := Option.bind_eq_some_iff.mp choice
        obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp aux
        cases built
        cases Option.some.inj commit
        intro pos neg
        change a = .dupPos at pos
        change b = .dupNeg at neg
        subst a
        subst b
        contradiction

private theorem along (run : Schedule.Trace Framed fs g h) (off : separate fs = true)
    (o : Oracle) (past : List Frame) : Along o past fs := by
  induction run generalizing past with
  | nil => trivial
  | cons edge _ ih =>
    obtain ⟨now,rest⟩ := Bool.and_eq_true_iff.mp off
    exact ⟨agrees edge now o past,ih rest _⟩

theorem coupled (run : Schedule.Trace Framed fs (init A t) raw)
    (off : separate fs.reverse = true) (o : Oracle) :
    GroupedRefinement.CoupledPrefix o A t fs raw := by
  have single : separate fs = true := by simpa [separate] using off
  have initial : erase (init A t) = compileRoot A t := GroupedRequestMachine.erase_decorate ..
  exact ⟨run,by simpa [refInit,initial] using
    GroupedReferenceProjection.reflect_frames run (along run single o [])⟩

/-- Allocation preserves distinct node identifiers even on a prefix with
    fan/fan meetings or unresolved free source variables. -/
theorem nodeIds (run : Schedule.Trace Framed fs (init A t) raw) :
    (raw.nodes.map Prod.fst).Nodup := by
  have ids := ((List.reverse_perm (rootFragment A t).1.nodes).map Prod.fst).nodup_iff.mpr
    (rootFragment_partial A t).ids
  apply ReachableNodeIds.graph_prefix (GroupedReferenceProjection.trace_physical
    (GroupedReferenceProjection.frames_raw run)).steps
  change ((init A t).nodes.map Prod.fst).Nodup
  simpa only [init,GroupedRequestMachine.decorate,compileRoot,List.map_map,Function.comp_def] using ids

end S8S10.PortOrigin.SoleFanTraceProjection
