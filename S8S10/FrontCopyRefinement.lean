import S8S10.FrontCopyReplay
import S8S10.FrontCopyAvailability
import S8S10.RetainedRoot

namespace S8S10.PortOrigin.FrontCopyRefinement

open FrontCopyMachine (machine implementation)
open FrontCopyReplay (oracle)
open GroupedReferenceProjection (charge)
open GroupedRequestMachine (Node Record erase eraseTag)
open Schedule (Trace Steps Terminal)

/-- The reference reads the decoration reconstructed from its own erased
    initial graph and chronological native history. -/
def observation : ReferenceObservation where
  denotes r := RetainedRoot.physical (graphOf (FrontCopyReplay.decode r))
  unique := fun a b => RetainedRoot.physical_unique a b

def Related (r : RefState) (g : Live implementation) : Prop :=
  r.net.WellFormed nativeSignature [.neg] ∧ graphOf (FrontCopyReplay.decode r) = g.val

/-- Both endpoints and the charge belong to the firing described by this
    exact native frame, including its two principal IDs. -/
def Site (r : RefState) (g : Graph Node) (c : Charge) (h : Graph Node) (f : Frame) : Prop :=
  r.net = f.before ∧ g = graphOf (FrontCopyReplay.decode r) ∧ c = charge f ∧
    ∃ u, RefFire oracle r f u ∧ h = graphOf (FrontCopyReplay.decode u)

/-- The two principal IDs in a matched frame locate a real physical pair.
    Its rule accounts for the entire charge and produces the specified target. -/
theorem Site.occurrence {g : Live implementation} (site : Site r g.val c h f) :
    ∃ a b patch,
      ActiveAt (cellSignature Record Empty) (FrontCopyReplay.decode r) f.positiveId f.negativeId a b ∧
      FrontCopyMachine.rule a b = some patch ∧ patch.commit = some f.action ∧
      c = ⟨patch.commit,managerCount patch.rhs⟩ ∧
      graphOf (contract (cellSignature Record Empty) (FrontCopyReplay.decode r)
        f.positiveId f.negativeId a b patch.rhs) = h := by
  obtain ⟨_,rep,cost,u,edge,target⟩ := site
  obtain ⟨a,b,patch,active,found,paid,rhs⟩ := FrontCopyReplay.native_occurrence edge
    (FrontCopyAvailability.enabled_total g _ rep.symm)
  exact ⟨a,b,patch,active,found,paid,by simp [cost,charge,paid,noManagers],rhs ▸ target.symm⟩

def interpretation : Interpretation Record Empty where
  represents g native := Graph.mapLabels eraseTag g = native
  site := Site

private theorem before (step : RefFire o r f u) : r.net = f.before := by cases step; rfl

private theorem decoded_wf (wf : r.net.WellFormed nativeSignature [.neg]) :
    (FrontCopyReplay.decode r).WellFormed (cellSignature Record Empty) [.neg] := by
  change (GroupedRequestMachine.decorate r.net _).wellFormedB _ _ = true
  rw [GroupedRequestMachine.decorate_wellFormed]
  exact wf

/-- Both simulations use exactly one counted physical contraction for each
    native frame. No silent administrative steps are necessary. -/
def refinement : Refinement oracle implementation RetainedRoot.physical observation where
  enabled := FrontCopyAvailability.enabled_total
  wiring := Live.has_wellFormed
  related := Related
  corresponds r g c h f := Site r g.val c h.val f
  initial A t closed := ⟨compileRoot_wellFormed A t closed,
    congrArg graphOf (FrontCopyReplay.decode_initial A closed)⟩
  forward := by
    intro r g c h rel fire
    obtain ⟨wf,rep⟩ := rel
    have step : Fire machine (graphOf (FrontCopyReplay.decode r)) c h.val := rep ▸ fire
    obtain ⟨f,u,edge,cost,target⟩ := FrontCopyReplay.physical_step (decoded_wf wf) step
    exact .inr ⟨f,u,cost ▸ rfl,⟨before edge,rep.symm,cost,u,edge,target.symm⟩,
      edge,edge.wellFormed wf,target⟩
  replay := by
    intro r f u g rel edge
    obtain ⟨wf,rep⟩ := rel
    have raw := FrontCopyReplay.native_step edge (FrontCopyAvailability.enabled_total g (FrontCopyReplay.decode r) rep)
    obtain ⟨h,target,step⟩ := live_admits (B := implementation) (s := g) (rep ▸ raw)
    refine ⟨[],g,charge f,h,.nil,rfl,⟨wf,rep⟩,step,rfl,?_,edge.wellFormed wf,target.symm⟩
    exact ⟨before edge,rep.symm,rfl,u,edge,target⟩
  finish := by
    intro r g rel stop
    refine ⟨[],g,.nil,rfl,rel,?_⟩
    rintro h ⟨c,step⟩
    have raw : Fire machine (graphOf (FrontCopyReplay.decode r)) c h.val := rel.2 ▸ step
    obtain ⟨f,u,edge,_,_⟩ := FrontCopyReplay.physical_step (decoded_wf rel.1) raw
    exact stop u ⟨f,edge⟩
  observe := by
    intro r g rel _ v
    change RetainedRoot.physical g.val v ↔ RetainedRoot.physical (graphOf (FrontCopyReplay.decode r)) v
    rw [rel.2]
  diamond := PhysicalSquare.live_diamond implementation

theorem work_eq_reference (closed : t.Closed) (refRun : Steps (RefStep oracle) u (refInit A t) r)
    (refHalt : Terminal (RefStep oracle) r)
    (path : Trace (LiveFire implementation) cs (start implementation A t closed) h)
    (halt : Terminal (RunStep implementation) h) :
    Cost.work (managerCount (implementation.initial A t)) cs = u :=
  refinement.work_eq_reference FrontCopyMachine.no_managers (fun e => FrontCopyMachine.commit_visible e)
    closed refRun refHalt path halt

theorem cost : CostBound oracle implementation (fun _ u => u) :=
  FrontCopyMachine.cost_of_refinement refinement

/-- For this reconstructed oracle and observer, the remaining public
    obligation is adequacy for the independently specified source meaning. -/
theorem meets_iff (meaning : Paired) :
    MeetsSpec meaning oracle implementation interpretation RetainedRoot.physical (fun _ u => u) observation ↔
      ReferenceAdequate meaning oracle observation := by
  refine ⟨fun met => met.1,fun base => ⟨base,cost,refinement,?_,fun _ _ _ _ _ atSite => atSite⟩⟩
  intro r g rel
  show Graph.mapLabels eraseTag g.val = graphOf r.net
  rw [← rel.2]
  exact congrArg graphOf (GroupedRequestMachine.erase_decorate ..)

end S8S10.PortOrigin.FrontCopyRefinement
