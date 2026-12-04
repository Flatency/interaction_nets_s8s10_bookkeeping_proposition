import S8S10.AmbientResultCertificate

namespace S8S10.PortOrigin.SharedResultCertificate

open FrontCopySoundnessTest (source placement normalForm closed)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Terminal)
open AmbientResultCertificate (verify)

/-- Normalize C₂ C₂ inside the argument before the outer beta copies it. -/
def betaSteps : List Source.Addr :=
  let localCuts : List Source.Addr := [[],[.body],[.body,.body,.fn],[.body,.body],
    [.body,.body,.arg,.arg,.fn],[.body,.body,.arg,.arg]]
  localCuts.map ([.body,.arg] ++ ·) ++ [[.body]]

theorem source_script : betaSteps.length = 7 ∧
    (FiniteSourceHistory.run (FiniteSourceHistory.initial source) betaSteps).map Development.Marked.erase = some normalForm := by
  decide +kernel

/-- The terminal still contains a positive fan blocking the ordinary root.
    Every terminating schedule for this placement nevertheless admits a
    finite certificate for the two Church fours, with ambient depth 80. -/
theorem terminal (path : Steps (RefStep compareRequests) k (refInit placement source) r)
    (stop : Terminal (RefStep compareRequests) r) :
    k = 64 ∧ Readback.graphRoot? (graphOf r.net) = none ∧
      verify r 80 betaSteps = some normalForm := by
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,actual,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial placement source closed) path
  have halt := sim.coupled_halt FrontCopyMachine.commit_visible rel stop
  obtain ⟨u,eq,graph,_⟩ := FrontCopySoundnessTest.every_physical_maximal (.finite actual halt)
  obtain ⟨count,ident⟩ := Prod.mk.inj (Option.some.inj eq)
  subst u
  have raw : graphOf (FrontCopyReplay.decode r) = graphOf FrontCopySoundnessTest.terminalNet := rel.1.2.trans graph
  have bare := congrArg (Graph.mapLabels GroupedRequestMachine.eraseTag) raw
  change graphOf (GroupedRequestMachine.erase (FrontCopyReplay.decode r)) = _ at bare
  rw [show GroupedRequestMachine.erase (FrontCopyReplay.decode r) = r.net from GroupedRequestMachine.erase_decorate ..] at bare
  have blocked : Readback.graphRoot? (graphOf r.net) = none :=
    (congrArg Readback.graphRoot? bare).trans FrontCopySoundnessTest.ordinary_blocked
  have read : AmbientResultCertificate.readAt r 80 = some normalForm := by
    rw [AmbientResultCertificate.readAt,blocked,raw]
    exact congrArg (fun x : Option Term => none <|> x) AmbientCopyObservation.terminal_read
  obtain ⟨u,legal,erase⟩ := Option.map_eq_some_iff.mp source_script.2
  exact ⟨count,blocked,AmbientResultCertificate.verify_of_read closed path stop read legal erase
    FrontCopySoundnessTest.normalizes.2⟩

theorem attained :
    ∃ r, ReferenceDriver.finish? compareRequests 64 (refInit placement source) = some r ∧
      Readback.graphRoot? (graphOf r.net) = none ∧ verify r 80 betaSteps = some normalForm := by
  obtain ⟨s,pre,halt,_⟩ := FrontCopySoundnessTest.reference_failure
  obtain ⟨r,found⟩ := ReferenceDriver.finish_of_bound
    (fun _ _ path => NativeDriverBound.prefix_le_halt closed pre halt path)
  obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨_,blocked,cert⟩ := terminal path stop
  exact ⟨r,found,blocked,cert⟩

end S8S10.PortOrigin.SharedResultCertificate
