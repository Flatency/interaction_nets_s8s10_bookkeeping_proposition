import S8S10.LampingSourceRealization
import Lamping.Lambda.ProjectionSelections

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open AG (ActualNet Boundary GraphTrace Matches)
open AG.Readback (ExecutableNet)
open AG.ExposureScheduling
open Lambda.Labelled (LTerm)

/-- A single real beta site reached from the original graph. Its two endpoints
    interpret the terms on either side of the family development. -/
def FamilyAccess (src mid dst : Lambda.Term) (members : List Lambda.Path)
    (before after_ : ActualNet (Boundary src)) : Prop :=
  ∃ (entry : ExecutableNet (Boundary src)) (redex : Lambda.RedexOcc mid)
    (exposed : FiniteAuxExposure entry (.inl ()) mid redex AG.initialBoundaryPolarity)
    (past : List AG.Schema),
    GraphTrace (ActualNet.initial src) entry.graph past ∧
    before = exposed.target.graph ∧ after_ = exposed.betaRecipe.target.graph ∧
    (∀ q, q ∈ exposed.betaRecipe.site.betaSyntaxFiber (.inl ()) mid ↔ q ∈ members) ∧
    GraphTrace (ActualNet.initial src) before (past ++ exposed.schemas) ∧
    AG.GraphStep (.beta exposed.access.connection.appIndex) before after_ ∧
    Matches before.net (.inl ()) mid ∧ Matches after_.net (.inl ()) dst

theorem FamilyAccess.after_matches (stage : FamilyAccess src mid dst members before after_) :
    Matches after_.net (.inl ()) dst := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := stage
  exact h

theorem FamilyAccess.reachable (stage : FamilyAccess src mid dst members before after_) :
    AG.GraphReachable (ActualNet.initial src) after_ := by
  obtain ⟨_,_,_,_,_,_,_,_,arrived,beta,_,_⟩ := stage
  exact ⟨_,arrived.trans (.single beta)⟩

/-- Apply the upstream family replay to a finite prefix and retain the actual
    next site, including its full fibre and both matching graphs. -/
theorem realize_stage (closed : Lambda.Closed src) (past : Lambda.ParallelHistory src mid)
    (legal : Lambda.CompleteDerivation past) (given : Lambda.ParallelStep members mid dst)
    (whole : Lambda.CompleteFamilyStep past given) :
    ∃ before after_, FamilyAccess src mid dst members before after_ := by
  suffices labelled : ∀ (original : LTerm), original.erase = src → Lambda.Labelled.INIT original →
      ∃ before after_, FamilyAccess src mid dst members before after_ from
    labelled _ (Lambda.Labelled.erase_initLabels _) (Lambda.Labelled.init_is_INIT _)
  intro original same init
  subst src
  obtain ⟨entry,current,schemas,raw,endpoint,projection,perm,domain⟩ :=
    finiteGivenFamilyReplay (ExecutableNet.initial _) rfl init closed (initial_domain closed) legal
  subst mid
  have family := whole.prefix_permutation perm.symm
  let exposed := computeGivenFamilyExposure entry domain family
    (fun r => labelledExposureOccurrence_of_redex current (projection.label_history.closed closed) r)
  have arrived := projection.append_auxiliary exposed.trace exposed.auxOnly
  have member := (selectGivenFamilyRepresentative family).property
  have fiber := exposedBetaFiber_iff_givenSelection exposed init closed arrived raw rfl given family member
  obtain ⟨_,_,event,_,_,done_⟩ :=
    exposedBetaReplay_givenStage exposed init closed arrived raw rfl given family member
  exact ⟨_,_,entry,_,exposed,schemas,projection.graph_trace,rfl,rfl,fiber,arrived.graph_trace,
    event.graph_step,exposed.domain.matching,done_⟩

/-- All surviving copies of a single original redex form a whole family
    after one parallel step, provided at least one survives. -/
theorem residual_family (first : Lambda.ParallelStep f t u) (old : Lambda.RedexOcc t)
    (next : Lambda.ParallelStep (first.residualSet [old.val]) u v)
    (nonempty : first.residualSet [old.val] ≠ []) :
    Lambda.CompleteFamilyStep (.single first) next := by
  have residual (s : Lambda.RedexOcc u) :
      s.val ∈ first.residualSet [old.val] ↔
        Lambda.FamilyEq ⟨t,.nil t,old⟩ ⟨u,.single first,s⟩ := by
    rw [Lambda.initial_family_iff,Lambda.ParallelHistory.single_derivation,
      first.mem_residualSet_iff (fun _ h => List.mem_singleton.mp h ▸ old.property)]
    constructor
    · rintro ⟨r,mem,h⟩
      obtain rfl : r = old := Subtype.ext (List.mem_singleton.mp mem)
      exact h
    · exact fun h => ⟨old,List.mem_singleton_self _,h⟩
  obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  let r : Lambda.RedexOcc u := ⟨p,first.residualSet_valid p mem⟩
  have shared := (residual r).mp mem
  exact ⟨first.residualSet_valid,r,mem,fun s =>
    (residual s).trans ⟨fun h => shared.symm.trans h,fun h => shared.trans h⟩⟩

noncomputable def developSelection (ps : List Lambda.Path) (t : Lambda.Term) :
    Lambda.ParallelStep ps t (Lambda.Marked.dev (Lambda.Marked.mark ps t)).erase :=
  let h := (Lambda.Marked.steps_to_dev (Lambda.Marked.mark ps t)).relativeHistory
  ⟨h.choose,_,(Lambda.Marked.completeOld_iff ps t).mpr ⟨h.choose_spec,Lambda.Marked.normal_dev _⟩,rfl⟩

/-- Compute the whole second family after a prescribed first beta. Neither
    its member list nor the number of surviving copies is a premise. -/
theorem realize_copies (closed : Lambda.Closed t) (turn : Lambda.BetaAt t p u)
    (old : Lambda.RedexOcc t) (survives : (Lambda.singleContraction turn).residualSet [old.val] ≠ []) :
    let ps := (Lambda.singleContraction turn).residualSet [old.val]
    ∃ before after_, FamilyAccess t u (Lambda.Marked.dev (Lambda.Marked.mark ps u)).erase ps before after_ :=
  realize_stage closed _ (.step (.nil _) (initial_family turn)) (developSelection _ _)
    (residual_family _ old _ survives)

end S8S10.PortOrigin.LampingProjection
