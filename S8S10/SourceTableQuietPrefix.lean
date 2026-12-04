import S8S10.SourceTableReference
import S8S10.FirstCommPhysicalPrefixes

namespace S8S10.PortOrigin.SourceTableReference

open Schedule (Trace Steps)
open GroupedReferenceProjection (charge)
open SourceTableSemantics (Reader Fires Compatible)
open FirstCommPhysicalPrefixes (NoMeeting)

/-- Ordinary native frames require no source-table query. -/
private theorem quiet_frames {R : Reader} (path : Trace (RefFire o) fs r u)
    (quiet : NoMeeting (fs.map charge)) : Trace (Fires R t) fs r u := by
  induction path with
  | nil => exact .nil
  | @cons r f v fs u step _ ih =>
    have off : f.action.pairing = none := quiet (charge f) (by simp)
    refine .cons (SourceTableSemantics.of_justified step (fun b hit => ?_)) (ih ?_)
    · rw [off] at hit
      contradiction
    · intro c mem
      exact quiet c (List.mem_cons_of_mem _ mem)

/-- After any justified crossing, every finite physical interval without
    another fan/fan is replayable even if the reader is partial elsewhere.
    This also covers observation immediately after the crossing. -/
theorem quiet_physical_prefix (ok : Compatible R) (ct : t.Closed)
    (before : Trace (Fires R t) hs (refInit A t) r)
    (actual : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target)
    (quiet : NoMeeting cs) :
    ∃ fs u, Trace (Fires R t) fs r u ∧ cs = fs.map charge ∧
      graphOf (FrontCopyReplay.decode u) = target ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      ∀ v, FrontCopyTerminal.fanObservation.denotes u v ↔ RetainedRoot.physical target v := by
  have pre := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp before).1.steps
  obtain ⟨fs,u,path,paid,net,reads,root⟩ := FrontCopyPrefixRead.lift ct pre actual
  exact ⟨fs,u,quiet_frames path (paid ▸ quiet),paid,net,reads,root⟩

end S8S10.PortOrigin.SourceTableReference
