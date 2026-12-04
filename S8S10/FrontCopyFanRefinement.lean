import S8S10.FrontCopyTerminal
import S8S10.FrontCopyFanHistory
import S8S10.OracleTransport

namespace S8S10.PortOrigin.FrontCopyFanRefinement

open FrontCopyMachine (machine implementation)
open FrontCopyFanHistory (compareRequests)
open FrontCopyTerminal (fanObservation)
open GroupedRequestMachine (Node Record erase eraseTag)
open Schedule (Trace Steps Terminal)

/-- Each scheduled firing, with the identical frame and target history,
    is legal under either oracle at every reachable native state. -/
theorem fire_iff (closed : t.Closed) (pre : Steps (RefStep anyOracle) k (refInit A t) r) :
    RefFire compareRequests r f u ↔ RefFire FrontCopyReplay.oracle r f u :=
  ⟨fun edge => OracleTransport.fire edge _ (fun _ _ active => (FrontCopyFanHistory.compare_eq closed pre active).symm),
   fun edge => OracleTransport.fire edge _ (fun _ _ active => FrontCopyFanHistory.compare_eq closed pre active)⟩

private def Reachable (r : RefState) : Prop :=
  ∃ A t, t.Closed ∧ ∃ k, Steps (RefStep compareRequests) k (refInit A t) r

private theorem Reachable.snoc (reachable : Reachable r) (edge : RefFire compareRequests r f u) :
    Reachable u := by
  obtain ⟨A,t,closed,k,pre⟩ := reachable
  exact ⟨A,t,closed,k+1,pre.snoc ⟨f,edge⟩⟩

private theorem Reachable.same (reachable : Reachable r) :
    RefFire compareRequests r f u ↔ RefFire FrontCopyReplay.oracle r f u := by
  obtain ⟨_,_,closed,_,pre⟩ := reachable
  exact fire_iff closed pre

/-- Interpretation of a commit using only its actual raw redex, charged
    patch and before/after graphs. No reference labelling procedure enters it. -/
def Site (r : RefState) (g : Graph Node) (c : Charge) (h : Graph Node) (f : Frame) : Prop :=
  ∃ raw a b patch, graphOf raw = g ∧ erase raw = r.net ∧ r.net = f.before ∧
    ActiveAt (cellSignature Record Empty) raw f.positiveId f.negativeId a b ∧
    FrontCopyMachine.rule a b = some patch ∧ patch.commit = some f.action ∧
    c = ⟨patch.commit,managerCount patch.rhs⟩ ∧
    graphOf (contract (cellSignature Record Empty) raw f.positiveId f.negativeId a b patch.rhs) = h

def interpretation : Interpretation Record Empty where
  represents g bare := Graph.mapLabels eraseTag g = bare
  site := Site

private theorem concrete {g : Live implementation} (site : FrontCopyRefinement.Site r g.val c h f) :
    Site r g.val c h f := by
  obtain ⟨a,b,patch,active,chosen,paid,cost,target⟩ := site.occurrence
  exact ⟨FrontCopyReplay.decode r,a,b,patch,site.2.1.symm,GroupedRequestMachine.erase_decorate ..,
    site.1,active,chosen,paid,cost,target⟩

/-- The public oracle and reference read now use only histories of source
    copy requests. The simulation invariant also tracks a concrete witness
    for the physical records owned by the local implementation. -/
def refinement : Refinement compareRequests implementation RetainedRoot.physical fanObservation where
  enabled := FrontCopyRefinement.refinement.enabled
  wiring := FrontCopyRefinement.refinement.wiring
  related r g := FrontCopyRefinement.Related r g ∧ Reachable r
  corresponds r g c h f := Site r g.val c h.val f
  initial A t closed := ⟨FrontCopyRefinement.refinement.initial A t closed,A,t,closed,0,.nil⟩
  forward := by
    intro r g c h rel step
    obtain ⟨old,reach⟩ := rel
    rcases FrontCopyRefinement.refinement.forward old step with silent|visible
    · exact .inl ⟨silent.1,silent.2,reach⟩
    · obtain ⟨f,u,paid,site,native,after⟩ := visible
      have edge := reach.same.mpr native
      exact .inr ⟨f,u,paid,concrete site,edge,after,reach.snoc edge⟩
  replay := by
    intro r f u g rel edge
    obtain ⟨old,reach⟩ := rel
    obtain ⟨cs,m,c,h,path,silent,mid,step,paid,site,after⟩ :=
      FrontCopyRefinement.refinement.replay old (reach.same.mp edge)
    exact ⟨cs,m,c,h,path,silent,⟨mid,reach⟩,step,paid,concrete site,after,reach.snoc edge⟩
  finish := by
    intro r g rel stop
    obtain ⟨old,reach⟩ := rel
    have terminal : Terminal (RefStep FrontCopyReplay.oracle) r :=
      fun u ⟨f,edge⟩ => stop u ⟨f,reach.same.mpr edge⟩
    obtain ⟨cs,h,path,silent,after,halt⟩ := FrontCopyRefinement.refinement.finish old terminal
    exact ⟨cs,h,path,silent,⟨after,reach⟩,halt⟩
  observe := by
    intro r g rel stop v
    obtain ⟨old,_,_,closed,_,pre⟩ := rel
    exact (FrontCopyRefinement.refinement.observe old stop v).trans (FrontCopyTerminal.fan_read_iff closed pre).symm
  diamond := FrontCopyRefinement.refinement.diamond

theorem work_eq_reference (closed : t.Closed) (reference : Steps (RefStep compareRequests) u (refInit A t) r)
    (halted : Terminal (RefStep compareRequests) r)
    (physical : Trace (LiveFire implementation) cs (start implementation A t closed) h)
    (halt : Terminal (RunStep implementation) h) :
    Cost.work (managerCount (implementation.initial A t)) cs = u :=
  refinement.work_eq_reference FrontCopyMachine.no_managers (fun step => FrontCopyMachine.commit_visible step)
    closed reference halted physical halt

theorem cost : CostBound compareRequests implementation (fun _ u => u) :=
  FrontCopyMachine.cost_of_refinement refinement

theorem meets_iff (meaning : Paired) :
    MeetsSpec meaning compareRequests implementation interpretation RetainedRoot.physical
      (fun _ u => u) fanObservation ↔ ReferenceAdequate meaning compareRequests fanObservation := by
  refine ⟨fun met => met.1,fun base => ⟨base,cost,refinement,?_,fun _ _ _ _ _ site => site⟩⟩
  intro r g rel
  show Graph.mapLabels eraseTag g.val = graphOf r.net
  rw [← rel.1.2]
  exact congrArg graphOf (GroupedRequestMachine.erase_decorate ..)

/-- With normality of every successful terminal read already established,
    only the fan answers, existence of a beta-convertible terminal read, and
    termination of the conservative translation remain. -/
theorem meets_iff_conversion (meaning : Paired) :
    MeetsSpec meaning compareRequests implementation interpretation RetainedRoot.physical
      (fun _ u => u) fanObservation ↔
    Answers meaning compareRequests ∧
      (∀ {A t k r}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
        Terminal (RefStep compareRequests) r →
        ∃ v, fanObservation.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) →
        ∃ k r, Steps (RefStep compareRequests) k (refInit allLAPP t) r ∧
          Terminal (RefStep compareRequests) r) :=
  (meets_iff meaning).trans (referenceAdequate_iff_conversion meaning compareRequests fanObservation
    FrontCopyTerminal.terminal_normal)

end S8S10.PortOrigin.FrontCopyFanRefinement
