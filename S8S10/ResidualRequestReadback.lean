import S8S10.ResidualRequestAlignment
import S8S10.FirstCommRoot
import S8S10.FirstCommPhysicalPrefixes

namespace S8S10.PortOrigin.ResidualRequestReadback

open GroupedRequestMachine (Node init erase machine implementation)
open GroupedReferenceProjection (Framed charge)
open GroupedRefinement (CoupledPrefix)
open ResidualRequestAlignment (keyAt)
open Schedule (Trace)

abbrev observation := IntervalRoot.reference keyAt

abbrev atFuel (r : RefState) (k : Nat) :=
  LineageRootObservation.read r.net (keyAt r) k ⟨[],fun _ => [],.pin 0⟩

/-- The two decoders agree on every finite prefix and every fuel, including
    when they have not yet returned a term. -/
theorem finite_read (closed : t.Closed) (run : Trace Framed fs (init A t) raw) (k : Nat) :
    atFuel ⟨erase raw,fs.reverse⟩ k = GroupedKeyedObservation.atFuel (graphOf raw) k := by
  rw [GroupedKeyedObservation.representative raw (SoleFanTraceProjection.nodeIds run)]
  refine RootRequestAgreement.read_eq raw (keyAt ⟨erase raw,fs.reverse⟩) id Function.injective_id ?_
    k [] (fun _ => []) (fun _ => []) (.pin 0) (fun _ => rfl)
  intro n look
  simpa using ResidualRequestAlignment.queried closed run look

theorem agreement (closed : t.Closed) (run : Trace Framed fs (init A t) raw) (v : Term) :
    RetainedRoot.physical (graphOf raw) v ↔ observation.denotes ⟨erase raw,fs.reverse⟩ v := by
  cases sep : SoleFanAncestry.separate fs.reverse with
  | true => exact IntervalRoot.agreement_before_meeting closed run sep v
  | false =>
    change RetainedRoot.atRoot (graphOf (erase raw)) _ _ ↔ RetainedRoot.atRoot (graphOf (erase raw)) _ _
    cases hit : Readback.graphRoot? (graphOf (erase raw)) with
    | some => simp [RetainedRoot.atRoot,hit]
    | none =>
      simp only [RetainedRoot.atRoot,hit,IntervalRoot.shared,sep,Bool.false_eq_true,if_false]
      change (∃ k, GroupedKeyedObservation.atFuel (graphOf raw) k = some v) ↔
        ∃ k, atFuel ⟨erase raw,fs.reverse⟩ k = some v
      simp only [finite_read closed run]

theorem remaining (o : Oracle) : FirstCommRoot.RemainingAgreement o keyAt := by
  intro A t fs raw closed pre _ _ _
  refine ⟨id,Function.injective_id,fun n look => ?_⟩
  simpa using ResidualRequestAlignment.queried closed pre.physical look

private theorem along (fans : GroupedRefinement.FanCorrect o) (closed : t.Closed)
    (pre : CoupledPrefix o A t ps g) (run : Trace Framed fs g h) :
    GroupedReferenceProjection.Along o ps.reverse fs := by
  induction run generalizing ps with
  | nil => trivial
  | @cons g f h fs last edge _ ih =>
    have sound := GroupedRepresentativeFrames.agreement_of_sound edge
      (fun _ _ p n live d answer => fans closed pre _ _ p n live d answer)
    have native := GroupedReferenceProjection.reflect_step edge sound
    have next : CoupledPrefix o A t (ps ++ [f]) h :=
      ⟨pre.physical.append (.cons edge .nil),by simpa using pre.reference.append (.cons native .nil)⟩
    exact ⟨sound,by simpa using ih next⟩

/-- Retain the same concrete frames on the native reference path. -/
theorem native_frames (closed : t.Closed) (path : Trace Framed fs (init A t) raw) :
    Trace (RefFire ResidualRequestAlignment.compareRequests) fs (refInit A t) ⟨erase raw,fs.reverse⟩ := by
  have bare : erase (init A t) = compileRoot A t := GroupedRequestMachine.erase_decorate ..
  have start : CoupledPrefix ResidualRequestAlignment.compareRequests A t [] (init A t) :=
    ⟨.nil,by simp only [refInit,bare,List.reverse_nil]; exact .nil⟩
  have agree := along ResidualRequestAlignment.fan_correct closed start path
  simpa only [refInit,bare,List.reverse_nil,List.append_nil] using GroupedReferenceProjection.reflect_frames path agree

/-- Lift an actual physical schedule, retaining each charge, the identical
    native frames, and the resulting observations. -/
theorem from_quotient (closed : t.Closed)
    (run : Trace (Fire machine) cs (graphOf (init A t)) target) :
    ∃ raw fs, graphOf raw = target ∧ cs = fs.map charge ∧
      CoupledPrefix ResidualRequestAlignment.compareRequests A t fs raw ∧
      (∀ k, atFuel ⟨erase raw,fs.reverse⟩ k = GroupedKeyedObservation.atFuel target k) ∧
      ∀ v, RetainedRoot.physical target v ↔ observation.denotes ⟨erase raw,fs.reverse⟩ v := by
  obtain ⟨raw,fs,rfl,path,paid⟩ := FirstCommPhysicalPrefixes.lift_frames closed run rfl .nil
  have bare : erase (init A t) = compileRoot A t := GroupedRequestMachine.erase_decorate ..
  have start : CoupledPrefix ResidualRequestAlignment.compareRequests A t [] (init A t) :=
    ⟨.nil,by simp only [refInit,bare,List.reverse_nil]; exact .nil⟩
  have ok := along ResidualRequestAlignment.fan_correct closed start path
  have native := GroupedReferenceProjection.reflect_frames path ok
  exact ⟨raw,fs,rfl,paid,⟨path,by simpa only [refInit,bare,List.reverse_nil,List.append_nil] using native⟩,
    finite_read closed path,agreement closed path⟩

theorem meets (base : ReferenceAdequate meaning o observation)
    (binding : GroupedRefinement.CorrectAtFans meaning o) :
    MeetsSpec meaning o implementation GroupedRefinement.interpretation RetainedRoot.physical
      (fun _ u => u) observation := by
  apply GroupedRefinement.meets_with_observation base binding
  rintro r g ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ _ v
  exact rep ▸ agreement closed pre.physical v

/-- All remaining obligations for this structural oracle are the independent
    reference's answers, sound terminal reads, and conservative normalization. -/
theorem meets_iff_adequate (meaning : Paired) :
    MeetsSpec meaning ResidualRequestAlignment.compareRequests implementation GroupedRefinement.interpretation
      RetainedRoot.physical (fun _ u => u) observation ↔
      ReferenceAdequate meaning ResidualRequestAlignment.compareRequests observation :=
  ⟨fun h => h.1,fun base => meets base
    ((GroupedRefinement.correctAtFans_iff base.answers).mpr ResidualRequestAlignment.fan_correct)⟩

open ResidualRequestAlignment (compareRequests)

/-- The implementation simulates this particular structural oracle before
    asking whether it is adequate for lambda calculus. -/
def refinement : Refinement compareRequests implementation RetainedRoot.physical observation :=
  GroupedRefinement.buildWithObservation ResidualRequestAlignment.fan_correct Live.has_wellFormed
    (PhysicalSquare.live_diamond implementation) (by
      rintro _ _ ⟨A,t,closed,fs,raw,rep,rfl,pre⟩ _ v
      exact rep ▸ agreement closed pre.physical v)

theorem cost : CostBound compareRequests implementation (fun _ u => u) :=
  GroupedRequestMachine.cost_of_refinement refinement

/-- A single whole-net halt bounds *every* native schedule of this
    history-dependent oracle, even when native endpoint histories differ. -/
theorem maximal_of_physical (closed : t.Closed)
    (known : Trace (LiveFire implementation) cs (start implementation A t closed) h)
    (halt : Schedule.Terminal (RunStep implementation) h)
    (run : Schedule.MaximalRun (RefStep compareRequests) (refInit A t) outcome) :
    ∃ r, outcome = some (cs.length,r) ∧ ∀ v, observation.denotes r v ↔ RetainedRoot.physical h.val v := by
  cases run with
  | infinite diverges =>
    obtain ⟨r,pre⟩ := diverges.prefixOfLength (cs.length+1)
    obtain ⟨fs,path,len⟩ := pre.labels
    obtain ⟨ds,_,lift,paid,_⟩ := refinement.replayTrace path (refinement.initial A t closed)
    obtain ⟨rest,_,perm⟩ := Schedule.LabelDiamond.completePrefix (PhysicalSquare.labelDiamond implementation)
      known halt lift
    have length := perm.length_eq
    have bound := List.length_filterMap_le Charge.commit ds
    rw [paid,List.length_map,len] at bound
    simp only [List.length_append] at length
    omega
  | @finite k r pre stop =>
    have work := refinement.work_eq_reference GroupedRequestMachine.no_managers
      GroupedRequestMachine.commit_visible closed pre stop known halt
    rw [GroupedRequestMachine.no_managers.1 A t closed,
      GroupedRequestMachine.no_managers.work_eq_length known] at work
    obtain ⟨fs,path,_⟩ := pre.labels
    obtain ⟨_,_,lift,_,related⟩ := refinement.replayTrace path (refinement.initial A t closed)
    obtain ⟨_,_,finish,_,related',done_⟩ := refinement.finish related stop
    obtain ⟨eq,_⟩ := Schedule.LabelDiamond.agrees (PhysicalSquare.labelDiamond implementation)
      (lift.append finish) known done_ halt
    exact ⟨r,by rw [work],fun v => eq ▸ (refinement.observe related' done_ v).symm⟩

/-- This criterion leaves the binding predicate free. In particular,
    proving the first conjunct requires a meaning outside the record table. -/
theorem meets_iff (meaning : Paired) :
    MeetsSpec meaning compareRequests implementation GroupedRefinement.interpretation
      RetainedRoot.physical (fun _ u => u) observation ↔ Answers meaning compareRequests ∧
      (∀ {A t k r}, t.Closed → Schedule.Steps (RefStep compareRequests) k (refInit A t) r →
        Schedule.Terminal (RefStep compareRequests) r →
        ∃ v, observation.denotes r v ∧ Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {t}, t.Closed → (∃ v, t.NormalFormOf v) → ∃ k r,
        Schedule.Steps (RefStep compareRequests) k (refInit allLAPP t) r ∧
          Schedule.Terminal (RefStep compareRequests) r) :=
  (meets_iff_adequate meaning).trans (IntervalRoot.adequate_iff meaning compareRequests)

end S8S10.PortOrigin.ResidualRequestReadback
