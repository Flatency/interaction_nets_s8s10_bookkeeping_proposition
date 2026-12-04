import S8S10.LampingCurrentFamily
import Lamping.Lambda.CompleteFamiliesExhaustion

namespace S8S10.PortOrigin.LampingProjection

open Lamping Lambda

/-- Across a finite extension of a complete prefix, every occurrence in
    an already present family descends from a member present at the cut. -/
theorem family_across_prefix {past : ParallelHistory src mid}
    (complete : CompleteDerivation past) (tail : ParallelHistory mid dst)
    (r : RedexOcc mid) (s : RedexOcc dst) :
    FamilyEq ⟨mid,past,r⟩ ⟨dst,past.append tail,s⟩ ↔
      ∃ q : RedexOcc mid, FamilyEq ⟨mid,past,r⟩ ⟨mid,past,q⟩ ∧
        tail.derivation.Residual q s := by
  let current : RedexWithHistory src := ⟨mid,past,r⟩
  let future : RedexWithHistory src := ⟨dst,past.append tail,s⟩
  constructor
  · intro related
    obtain ⟨_,ancestor,canonical,represented,equivalent⟩ := current.canonical_exists
    have same : FamilyEq ancestor current := equivalent.symm
    have before : HistoryPrefix ancestor.history past :=
      (canonical_prefix_relative canonical represented same).prefix_development complete.develops_used
    have after : HistoryPrefix past future.history := ⟨tail,.refl _⟩
    have toFuture : Copy ancestor future :=
      (canonical_copy_iff_history_prefix canonical represented (same.trans related)).mpr (before.trans after)
    obtain ⟨q,toCut,rest,perm,residual⟩ := before.copy_interpolation after ancestor.redex s toFuture
    exact ⟨q,same.symm.trans (.copy toCut),((perm.cancel_prefix past).residual q s).mp residual⟩
  · rintro ⟨q,related,residual⟩
    exact related.trans (.copy ⟨tail,.refl _,residual⟩)

/-- The opposite edge of the parallel-moves square is a whole family
    relative to the original input whenever any member survived. -/
theorem residual_current_family {past : ParallelHistory src mid}
    (complete : CompleteDerivation past) (first : ParallelStep F mid u)
    {other : ParallelStep G mid v} (whole : CompleteFamilyStep past other)
    (next : ParallelStep (first.residualSet G) u dst) (survives : first.residualSet G ≠ []) :
    CompleteFamilyStep (past.append (.single first)) next := by
  obtain ⟨valid,r,_,members⟩ := whole
  have transported (s : RedexOcc u) :
      s.val ∈ first.residualSet G ↔ FamilyEq ⟨mid,past,r⟩ ⟨u,past.append (.single first),s⟩ := by
    rw [first.mem_residualSet_iff valid,family_across_prefix complete]
    simp only [ParallelHistory.single_derivation,members]
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ survives
  let q : RedexOcc u := ⟨p,first.residualSet_valid p hp⟩
  have related := (transported q).mp hp
  exact ⟨first.residualSet_valid,q,hp,fun s =>
    (transported s).trans ⟨fun h => related.symm.trans h,fun h => related.trans h⟩⟩

/-- Observe the actual last beta on this side of the square. If the other
    family vanished, the first beta itself was the last one. -/
def SquareSide {src mid u dst : Lambda.Term} (F residuals : List Lambda.Path)
    (before after_ : AG.ActualNet (AG.Boundary src)) : Prop :=
  if residuals = [] then u = dst ∧ FamilyAccess src mid u F before after_
  else FamilyAccess src u dst residuals before after_

theorem SquareSide.matches {F residuals : List Lambda.Path} {before after_ : AG.ActualNet (AG.Boundary src)}
    (side : SquareSide (mid := mid) (u := u) (dst := dst) F residuals before after_) :
    AG.Matches after_.net (.inl ()) dst := by
  unfold SquareSide at side
  split at side
  · exact side.1 ▸ side.2.after_matches
  · exact side.after_matches

theorem SquareSide.reachable {F residuals : List Lambda.Path} {before after_ : AG.ActualNet (AG.Boundary src)}
    (side : SquareSide (mid := mid) (u := u) (dst := dst) F residuals before after_) :
    AG.GraphReachable (AG.ActualNet.initial src) after_ := by
  unfold SquareSide at side
  split at side
  · exact side.2.reachable
  · exact side.reachable

theorem realize_square_side (closed : Closed src) {past : ParallelHistory src mid}
    (complete : CompleteDerivation past) {first : ParallelStep F mid u} {other : ParallelStep G mid v}
    (left : CompleteFamilyStep past first) (right : CompleteFamilyStep past other)
    (last : ParallelStep (first.residualSet G) u dst) :
    ∃ before after_, SquareSide (src := src) (mid := mid) (u := u) (dst := dst)
      F (first.residualSet G) before after_ := by
  unfold SquareSide
  split
  next empty =>
    have silent : ParallelStep [] u dst := empty ▸ last
    obtain ⟨b,a,stage⟩ := realize_stage closed _ complete first left
    exact ⟨b,a,(silent.endpoint (.empty u)).symm,stage⟩
  next survives =>
    exact realize_stage closed _ (.step complete left) last
      (residual_current_family complete first right last survives)

/-- The two current source families can be newly created. Both orders have
    a reachable physical last step, and the source paths form an actual
    permutation square. No nonempty residual or normal form is required. -/
theorem current_square (closed : Closed src) {past : ParallelHistory src mid}
    (complete : CompleteDerivation past) {first : ParallelStep F mid u} {other : ParallelStep G mid v}
    (left : CompleteFamilyStep past first) (right : CompleteFamilyStep past other) :
    ∃ (dst : Lambda.Term) (l : ParallelStep (first.residualSet G) u dst) (r : ParallelStep (other.residualSet F) v dst),
      PermEq (past.append (.cons first (.single l))) (past.append (.cons other (.single r))) ∧
      (∃ b a, SquareSide (src := src) (mid := mid) (u := u) (dst := dst) F (first.residualSet G) b a) ∧
      (∃ b a, SquareSide (src := src) (mid := mid) (u := v) (dst := dst) G (other.residualSet F) b a) := by
  obtain ⟨dst,l,r,_⟩ := parallel_moves first other
  exact ⟨dst,l,r,(PermEq.moves ⟨first,other,l,r⟩).prepend past,
    realize_square_side closed complete left right l,realize_square_side closed complete right left r⟩

/-- This order admits a physical last step. Every realization of that
    step answers all lexical binding queries, including negative ones. -/
def ReadsFamilyOrder (t result : S8S10.Term) (first : ParallelStep F mid u)
    (_other : ParallelStep G mid v) : Prop :=
  let side := SquareSide (src := encode t) (mid := mid) (u := u) (dst := encode result)
    F (first.residualSet G)
  (∃ b a, side b a) ∧ ∀ {b a}, side b a → ∀ use owner,
    AccessBinds a.net (.inl ()) use owner ↔ Source.binderAt result use = some owner

/-- The caller supplies just a finite complete prefix and two current
    redex occurrences. The family selections, the common reduct, and
    both physical binding observations follow from those inputs. -/
theorem current_binding_observation {t : S8S10.Term} (closed : t.Closed)
    {past : ParallelHistory (encode t) mid} (complete : CompleteDerivation past)
    (x y : RedexOcc mid) :
    ∃ F G result, familyAt (encode t) past.derivation.paths x.val = some F ∧
      familyAt (encode t) past.derivation.paths y.val = some G ∧ t.Reduces result ∧
      ReadsFamilyOrder t result (developSelection F mid) (developSelection G mid) ∧
      ReadsFamilyOrder t result (developSelection G mid) (developSelection F mid) := by
  obtain ⟨F,foundF,_,_⟩ := familyAt_spec past x
  obtain ⟨G,foundG,_,_⟩ := familyAt_spec past y
  let first := developSelection F mid
  let other := developSelection G mid
  obtain ⟨dst,l,_,_,⟨b,a,left⟩,⟨d,c,right⟩⟩ := current_square
    ((index_scoped t 0).mpr closed) complete
    (whole_of_familyAt past x foundF first) (whole_of_familyAt past y foundG other)
  let path := past.append (.cons first (.single l))
  obtain ⟨result,ran,eq⟩ := replay_history path.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase t))
  subst dst
  exact ⟨F,G,result.erase,foundF,foundG,
    FiniteSourceHistory.initial_erase t ▸ (FiniteSourceHistory.reach_of_run ran).erase,
    ⟨⟨b,a,left⟩,fun h _ _ => accessBinds_iff _ _ h.matches⟩,
    ⟨⟨d,c,right⟩,fun h _ _ => accessBinds_iff _ _ h.matches⟩⟩

end S8S10.PortOrigin.LampingProjection
