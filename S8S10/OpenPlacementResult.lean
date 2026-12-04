import S8S10.OpenCopyLocalResult
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.OpenPlacementResult

open Source (openSource)
open OpenTerminalChoice (intended)
open LastSplitDecision (policy)
open FrontCopyFanHistory (compareRequests)
open AffinePlacements (markings place)

theorem closed : openSource.Closed :=
  (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)

def finish (A : Placement) := ReferenceDriver.finish? compareRequests 40 (refInit A openSource)
def decisions (r : RefState) :=
  SourcePrefixReplay.accepts (fun s p n => some (LocalFanPatch.oracle policy s p n)) [] r.past.reverse
def result (r : RefState) := BinderNeighborSpec.verify r ReferenceCertificateExamples.openMoves 24 24

private def checked (A : Placement) := (finish A).any fun r =>
  21 ≤ r.past.length && r.past.length ≤ 40 && decisions r && result r == some intended

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_markings : (markings openSource).all (fun ps => checked (place ps)) = true := by decide +kernel

theorem certificate (A : Placement) : ∃ r, finish A = some r ∧ 21 ≤ r.past.length ∧ r.past.length ≤ 40 ∧
    decisions r = true ∧ result r = some intended := by
  obtain ⟨ps,mem,compiled⟩ := AffinePlacements.covers openSource A
  have test := List.all_eq_true.mp all_markings ps mem
  have start : refInit (place ps) openSource = refInit A openSource := congrArg (fun g => RefState.mk g []) compiled
  have same : finish (place ps) = finish A := congrArg (ReferenceDriver.finish? compareRequests 40) start
  rw [checked,same] at test
  cases h : finish A with
  | none => simp [h] at test
  | some r =>
    simp only [h,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
    exact ⟨r,rfl,test.1.1.1,test.1.1.2,test.1.2,test.2⟩

/-- The exact charged length depends only on the compiled marking. The
    physical scheduler is chosen after fixing the reference halt. -/
theorem all_schedules (A : Placement) : ∃ r, finish A = some r ∧ 21 ≤ r.past.length ∧ r.past.length ≤ 40 ∧
    ∀ {out}, Schedule.MaximalRun (RunStep (LocalFanPatch.implementation policy))
      (start _ A openSource closed) out → ∃ h, out = some (r.past.length,h) ∧ BinderNeighborRead.observes h.val intended ∧
        (∀ v, BinderNeighborRead.observes h.val v ↔ openSource.NormalFormOf v) ∧
        ∀ {cs}, Schedule.Trace (LiveFire (LocalFanPatch.implementation policy)) cs (start _ A openSource closed) h →
          Cost.work 0 cs = r.past.length := by
  obtain ⟨r,found,lo,hi,accepted,read⟩ := certificate A
  refine ⟨r,found,lo,hi,fun run => ?_⟩
  obtain ⟨h,out,nf,values,work⟩ := BinderNeighborSpec.maximal_of_verify closed found accepted read run
  exact ⟨h,out,(values _).mpr nf,values,work⟩

def profile (A : Placement) := (finish A).map fun r =>
  (r.past.length,r.past.reverse.filterMap (fun f : Frame => f.action.pairing))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extremes : profile allLAPP = some (40,[false,true,true,true]) ∧
    profile (fun _ => true) = some (21,[false,true]) := by decide +kernel

end S8S10.PortOrigin.OpenPlacementResult
