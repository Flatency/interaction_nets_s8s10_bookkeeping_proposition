import S8S10.LastCopyCollision

namespace S8S10.PortOrigin.LastCopyPlacements

open LastCopyCollision (source closed)
open ReferenceExamples (dupTerm)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps MaximalRun Terminal)
open Source (Addr)

def marking (outer fn arg : Bool) : Placement
  | [] => outer
  | [.fn,.body] => fn
  | [.arg,.body] => arg
  | _ => false

/-- Freezing the outer or function-body application incurs one additional
    interaction each. Freezing the application in D incurs two. -/
def steps (A : Placement) := 27 + (!A []).toNat + (!A [.fn,.body]).toNat + 2 * (!A [.arg,.body]).toNat

private def summary (r : RefState) :=
  (r.past.length,AmbientResultCertificate.verify r 0 [[],[],[]],
    SourcePrefixReplay.accepts (SingleIdentityScheduleAudit.lookup 1) [] r.past.reverse)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eight (o l r : Bool) :
    let A := marking o l r
    (ReferenceDriver.finish? compareRequests 31 (refInit A source)).map summary =
      some (steps A,some dupTerm,!r) := by
  cases o <;> cases l <;> cases r <;> decide +kernel

theorem marking_init (A : Placement) :
    refInit (marking (A []) (A [.fn,.body]) (A [.arg,.body])) source = refInit A source := by
  let B := marking (A []) (A [.fn,.body]) (A [.arg,.body])
  have fits : SourcePlacementRecovery.Agrees B A [] source := by
    simp [B,marking,SourcePlacementRecovery.Agrees,source,dupTerm]
  change refInit B source = _
  simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ fits]

theorem driver (A : Placement) : ∃ z, ReferenceDriver.finish? compareRequests 31 (refInit A source) = some z ∧
    z.past.length = steps A ∧ AmbientResultCertificate.verify z 0 [[],[],[]] = some dupTerm ∧
    SourcePrefixReplay.accepts (SingleIdentityScheduleAudit.lookup 1) [] z.past.reverse = !A [.arg,.body] := by
  have cert := eight (A []) (A [.fn,.body]) (A [.arg,.body])
  dsimp only at cert
  rw [marking_init] at cert
  obtain ⟨z,done_,eq⟩ := Option.map_eq_some_iff.mp cert
  exact ⟨z,done_,(Prod.mk.inj eq).1,(Prod.mk.inj (Prod.mk.inj eq).2).1,(Prod.mk.inj (Prod.mk.inj eq).2).2⟩

theorem labels (done_ : ReferenceDriver.finish? compareRequests 31 (refInit A source) = some z) :
    Trace (RefFire compareRequests) z.past.reverse (refInit A source) z := by
  obtain ⟨⟨_,_,path⟩,_⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := path.labels
  have hist : z.past = fs.reverse ++ [] := FixedReference.past_of_trace tr
  simpa [hist] using tr

/-- One source contraction of search per meeting suffices on all schedules
    exactly for the four placements with a frozen body application in D. -/
theorem bounded_coverage_iff (A : Placement) :
    NativeCoverageTree.Covered (SingleIdentityScheduleAudit.lookup 1) compareRequests (refInit A source) ↔
      A [.arg,.body] = false := by
  obtain ⟨z,done_,_,_,accepts⟩ := driver A
  rw [← SingleIdentityScheduleAudit.check_iff closed (labels done_) (ReferenceDriver.sound done_).2]
  change SourcePrefixReplay.accepts _ [] _ = true ↔ _
  rw [accepts]
  cases A [.arg,.body] <;> decide

/-- The physical readback, total cost and termination statements hold for
    every placement, including those missing a table in the bounded reader. -/
theorem all_schedules (A : Placement) :
    let B := FrontCopyMachine.implementation
    let initial := start B A source closed
    ∃ h, (∀ out, MaximalRun (RunStep B) initial out → out = some (steps A,h)) ∧
      (∀ v, AmbientCopySpec.physical h.val v ↔ source.NormalFormOf v) ∧
      ∀ cs, Trace (LiveFire B) cs initial h → Cost.work 0 cs = steps A := by
  obtain ⟨z,done_,len,check,_⟩ := driver A
  have tr := labels done_
  obtain ⟨stop,read,nf⟩ := (AmbientResultCertificate.exists_verify_iff closed tr.steps).mp
    ⟨0,[[],[],[]],check⟩
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,physical,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial A source closed) tr.steps
  have halt := sim.coupled_halt FrontCopyMachine.commit_visible rel stop
  have obs := (sim.observe rel halt dupTerm).2 read
  have total : z.past.reverse.length = steps A := by simpa only [List.length_reverse] using len
  refine ⟨h,fun out path => total ▸ PhysicalSquare.maximal physical halt path,fun v => ?_,fun cs path => ?_⟩
  · exact ⟨fun other => AmbientCopySpec.unique obs other ▸ nf,fun h => nf.unique h ▸ obs⟩
  · have eq := PhysicalSquare.maximal physical halt (.finite path.steps halt)
    exact (FrontCopyMachine.no_managers.work_eq_length path).trans ((Prod.mk.inj (Option.some.inj eq)).1.trans total)

end S8S10.PortOrigin.LastCopyPlacements
