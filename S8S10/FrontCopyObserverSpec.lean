import S8S10.SourceOracleCompletion
import S8S10.ConservativeCopyBound

namespace S8S10.PortOrigin.FrontCopyObserverSpec

open FrontCopyMachine (implementation)
open FrontCopyFanHistory (compareRequests)
open FrontCopyFanRefinement (interpretation BoundedCopies)
open Schedule (Steps Terminal)
open SourceOracleCompletion (meaning oracle Outside)

abbrev Reader := Observer GroupedRequestMachine.Record Empty

/-- The independently specified reference read must describe the physical
    quotient at every reachable halt. The choice of root observer leaves
    the local rewrite rules and charges fixed. -/
def Agreement (read : Reader) (obs : ReferenceObservation) : Prop :=
  ∀ {A t k r}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
    Terminal (RefStep compareRequests) r → ∀ v, read (graphOf (FrontCopyReplay.decode r)) v ↔ obs.denotes r v

variable {read : Reader}

def refinement (a : Agreement read obs) : Refinement compareRequests implementation read obs := {
  FrontCopyFanRefinement.refinement with
  observe := by
    intro r g rel stop v
    obtain ⟨A,t,closed,k,path⟩ := rel.2
    rw [← rel.1.2]
    exact a closed path (FrontCopyFanRefinement.refinement.terminal_reflects rel stop) v }

private theorem meets (a : Agreement read obs) :
    MeetsSpec relation compareRequests implementation interpretation read (fun _ u => u) obs ↔
      ReferenceAdequate relation compareRequests obs := by
  refine ⟨fun h => h.1,fun h => ⟨h,FrontCopyFanRefinement.cost,refinement a,?_,fun _ _ _ _ _ site => site⟩⟩
  intro r g rel
  show Graph.mapLabels GroupedRequestMachine.eraseTag g.val = graphOf r.net
  rw [← rel.1.2]
  exact congrArg graphOf (GroupedRequestMachine.erase_decorate ..)

/-- For any terminal observation that preserves the shape of a normal read,
    prove source conversion on the driver's completed runs and prove the copy
    bound only on normalizable, non-affine inputs with a beta redex. The seven
    source-recognized encounters are discharged for any finite observations. -/
theorem front_spec (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (outside : Outside remaining compareRequests) (a : Agreement read obs)
    (normal : ∀ {A t k r v}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
      Terminal (RefStep compareRequests) r → obs.denotes r v → v.normal = true) :
    MeetsSpec (meaning remaining) (oracle provide remaining) implementation interpretation read
        (fun _ u => u) obs ↔
      (∀ {A t k r}, t.Closed → ReferenceDriver.finish? compareRequests k (refInit A t) = some r →
        ∃ v, obs.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t : Term}, t.Closed → ¬ t.Affine → (∃ u, t.Beta u) → (∃ v, t.NormalFormOf v) →
        BoundedCopies allLAPP t) := by
  rw [SourceOracleCompletion.meets_iff .frontCopy provide outside,GridOrigin.Machine.oracle,meets a,
    referenceAdequate_iff_conversion _ _ _ normal,← ConservativeCopyBound.remaining_iff]
  have answers : Answers (meaning remaining) compareRequests :=
    (SourceOracleCompletion.candidate_answers .frontCopy).mpr outside
  rw [@and_iff_right (Answers (meaning remaining) compareRequests) _ answers]
  constructor
  · rintro ⟨sound,complete⟩
    constructor
    · intro A t k r ct done_
      obtain ⟨⟨_,_,run⟩,stop⟩ := ReferenceDriver.sound done_
      exact sound ct run stop
    · intro t ct nf
      obtain ⟨n,r,run,halt⟩ := complete ct nf
      obtain ⟨u,done_,_⟩ := (refinement a).drive_of_halt FrontCopyMachine.commit_visible
        ((refinement a).initial allLAPP t ct) run halt
      exact (FrontCopyFanRefinement.halt_iff_bounded_copies ct _).mp ⟨n,u,done_⟩
  · rintro ⟨sound,bound⟩
    constructor
    · intro A t k r ct run stop
      obtain ⟨u,done_,_,same⟩ := (refinement a).drive_of_halt FrontCopyMachine.commit_visible
        ((refinement a).initial A t ct) run stop
      obtain ⟨v,seen,beta⟩ := sound ct done_
      exact ⟨v,(same v).mpr seen,beta⟩
    · intro t ct nf
      obtain ⟨_,_,done_⟩ := (FrontCopyFanRefinement.halt_iff_bounded_copies ct _).mpr (bound ct nf)
      obtain ⟨⟨k,_,run⟩,stop⟩ := ReferenceDriver.sound done_
      exact ⟨k,_,run,stop⟩

end S8S10.PortOrigin.FrontCopyObserverSpec
