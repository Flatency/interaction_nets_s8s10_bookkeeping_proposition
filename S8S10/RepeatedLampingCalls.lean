import S8S10.LampingCurrentSquare
import S8S10.RepeatedLampingFamily

namespace S8S10.PortOrigin.RepeatedLampingCalls

open Lamping
open RepeatedSource (source afterOuter innerAfter afterCall₀ rightCallFirst)
open RepeatedLocalHistory (underLambda)
open RepeatedRecognition (Exposes)
open RepeatedLampingFamily (first physicalCutAt)
open LampingProjection (encode direction familyAt FamilyAccess AccessBinds)

def call (i : Bool) := (innerAfter i).map direction
def afterCall (i : Bool) := if i then rightCallFirst else afterCall₀

/-- A call created by the outer substitution is absent from the residual
    set of *all* original redexes. Its current family is a singleton. -/
theorem created_family (i : Bool) :
    call i ∉ first.residualSet (Lambda.redexPositions (encode source)) ∧
    familyAt (encode source) [[]] (call i) = some [call i] := by
  cases i <;> decide

private theorem rootComplete : Lambda.CompleteDerivation (.single first) :=
  .step (.nil _) (LampingProjection.initial_family _)

/-- Each created call can be the next physical beta after the outer family.
    The singleton fibre is derived from its source labels. -/
theorem expose_call (i : Bool) : ∃ before after_,
    FamilyAccess (encode source) (encode afterOuter.erase) (encode (afterCall i).erase)
      [call i] before after_ := by
  let r : Lambda.RedexOcc (encode afterOuter.erase) :=
    ⟨call i,(Lambda.mem_redexPositions _ _).mp (by cases i <;> decide)⟩
  obtain ⟨members,before,after_,computed,stage⟩ := LampingProjection.realize_current
    ((LampingProjection.index_scoped source 0).mpr RepeatedCoverageFrontier.closed) _ rootComplete r
  change familyAt (encode source) [[]] (call i) = some members at computed
  obtain rfl := Option.some.inj (computed.symm.trans (created_family i).2)
  have target : (Lambda.Marked.mark [call i] (encode afterOuter.erase)).dev.erase =
      encode (afterCall i).erase := by cases i <;> decide
  exact ⟨before,after_,target ▸ stage⟩

/-- The caller that just fired loses its outer lambda. The other caller's
    inner redex is still underneath that lambda. -/
def innerCut (fired copy : Bool) := if copy == fired then innerAfter copy else underLambda copy

theorem locate_after_call (pair : Exposes r p n copy) (fired : Bool) :
    physicalCutAt (afterCall fired) r p n = some (innerCut fired copy) := by
  simp only [physicalCutAt,pair.2]
  cases fired <;> cases copy <;> decide

private def owner (cut : Source.Addr) := cut ++ [.fn]
private def use (cut : Source.Addr) (j : Bool) := owner cut ++ [.body,if j then .arg else .fn]

/-- For two independently exposed native meetings, read both inner uses
    on the actual Lamping successor. Only the matching dynamic lambda binds
    them, including when just one of the two current addresses has moved. -/
theorem call_bindings (fired : Bool) :
    ∃ before after_, FamilyAccess (encode source) (encode afterOuter.erase) (encode (afterCall fired).erase)
      [call fired] before after_ ∧
      ∀ {row p n i col a b k}, Exposes row p n i → Exposes col a b k → ∀ j,
        (∃ v w, physicalCutAt (afterCall fired) row p n = some v ∧
          physicalCutAt (afterCall fired) col a b = some w ∧
          AccessBinds after_.net (.inl ()) (use v j) (owner w)) ↔ i = k := by
  obtain ⟨before,after_,stage⟩ := expose_call fired
  refine ⟨before,after_,stage,?_⟩
  intro row p n i col a b k left right j
  simp only [locate_after_call left,locate_after_call right,Option.some.injEq,
    LampingProjection.accessBinds_iff _ _ stage.after_matches]
  simp
  cases fired <;> cases i <;> cases k <;> cases j <;> decide

private theorem callTurn (i : Bool) : Lambda.BetaAt (encode afterOuter.erase) (call i)
    (encode (afterCall i).erase) :=
  LampingProjection.beta_at (s := afterOuter) (p := innerAfter i) (by cases i <;> decide)

private def headStep (i : Bool) := Lambda.singleContraction (callTurn i)

private theorem otherTurn (i : Bool) : Lambda.BetaAt (encode (afterCall i).erase) (call (!i))
    (encode RepeatedSource.beforeInner.erase) :=
  LampingProjection.beta_at (s := afterCall i) (p := innerAfter (!i))
    (u := RepeatedSource.beforeInner) (by cases i <;> decide)

private theorem other_survives (i : Bool) :
    (headStep i).residualSet [call (!i)] = [call (!i)] := by cases i <;> decide

private theorem wholeCall (i : Bool) : Lambda.CompleteFamilyStep (.single first) (headStep i) :=
  LampingProjection.whole_of_familyAt _ ⟨call i,(callTurn i).redex⟩ (created_family i).2 _

/-- The second physical beta in order `i` realizes the other created call.
    Membership is computed at the original source and transported through
    the first call. Its target is still before either inner redex fires. -/
def SecondCall (i : Bool) (before after_ : AG.ActualNet (AG.Boundary (encode source))) :=
  FamilyAccess (encode source) (encode (afterCall i).erase) (encode RepeatedSource.beforeInner.erase)
    [call (!i)] before after_

theorem orders_replayed :
    (∃ b a, SecondCall false b a) ∧ (∃ b a, SecondCall true b a) := by
  obtain ⟨dst,l,_,_,⟨b,a,left⟩,⟨d,c,right⟩⟩ := LampingProjection.current_square
    ((LampingProjection.index_scoped source 0).mpr RepeatedCoverageFrontier.closed) rootComplete
    (wholeCall false) (wholeCall true)
  have endStep : Lambda.ParallelStep ((headStep false).residualSet [call (!false)])
      (encode (afterCall false).erase) (encode RepeatedSource.beforeInner.erase) := by
    rw [other_survives false]
    exact Lambda.singleContraction (otherTurn false)
  obtain rfl := l.endpoint endStep
  change LampingProjection.SquareSide _ ((headStep false).residualSet [call (!false)]) _ _ at left
  change LampingProjection.SquareSide _ ((headStep true).residualSet [call (!true)]) _ _ at right
  simpa only [other_survives,LampingProjection.SquareSide,List.cons_ne_nil,if_false,SecondCall]
    using And.intro (Exists.intro b (Exists.intro a left)) (Exists.intro d (Exists.intro c right))

/-- Recover the owner and use independently at their native births.
    Two independently replayed Lamping graphs give the same answer for
    every choice of calls, source use, and before/after graph handles. -/
def AfterCallsBinds (g : AG.ActualNet (AG.Boundary (encode source)))
    (row : RefState) (p n : Nat) (col : RefState) (a b : Nat) (j : Bool) : Prop :=
  ∃ v w, physicalCutAt RepeatedSource.beforeInner row p n = some v ∧
    physicalCutAt RepeatedSource.beforeInner col a b = some w ∧
    AccessBinds g.net (.inl ()) (use v j) (owner w)

theorem both_orders_bind (left : SecondCall false beforeL afterL)
    (right : SecondCall true beforeR afterR) (rowKey : Exposes row p n i) (colKey : Exposes col a b k)
    (j : Bool) :
    (AfterCallsBinds afterL row p n col a b j ↔ i = k) ∧
    (AfterCallsBinds afterR row p n col a b j ↔ i = k) := by
  have atCut {s p n i} (pair : Exposes s p n i) :
      physicalCutAt RepeatedSource.beforeInner s p n = some (innerAfter i) := by
    simp only [physicalCutAt,pair.2]
    cases i <;> decide
  simp only [AfterCallsBinds,atCut rowKey,atCut colKey,Option.some.injEq,
    LampingProjection.accessBinds_iff _ _ left.after_matches,
    LampingProjection.accessBinds_iff _ _ right.after_matches]
  simp
  cases i <;> cases k <;> cases j <;> decide

end S8S10.PortOrigin.RepeatedLampingCalls
