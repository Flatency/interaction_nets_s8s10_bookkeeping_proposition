import S8S10.RepeatedNewbornObservation
import S8S10.ForkOperandReplay

namespace S8S10.PortOrigin.RepeatedOperandInterval

open RepeatedBinderHistory (positive negative xBinder)
open SecondMeetingBinding (Site)
open FrontCopyFanHistory (compareRequests)

/-- Read both producer histories at the current pair before looking up a
    binding in the marked root substitution. -/
def cell (r : RefState) (p n : Nat) (i j : Bool) := do
  let site ← FrozenFanContact.locate r p n
  site.cell (FiniteSourceHistory.initial RepeatedSource.source) i j

/-- The producer descriptor fixes the source operand. Replacing the lexical
    owner by the lambda from the other call must fail, even if both lambdas
    have the same static source address. -/
theorem owner_at_origin (located : FrozenFanContact.locate r p n =
    some (RepeatedNewbornObservation.sourceSite use)) (i j k : Bool) :
    cell r p n i j = some [(Lineage.inserted (positive i) (negative use),
      Lineage.inserted (positive k) xBinder)] ↔ i = j ∧ k = i := by
  simp only [cell,located,Option.bind_eq_bind,Option.bind_some,RepeatedNewbornObservation.source_cells]
  cases use <;> cases i <;> cases j <;> cases k <;> decide

/-- Test the claimed binder's dynamic call separately from both branch
    indices. At either newborn, the two variables have the same static
    origin, but substituting the other call's lambda fails this test. -/
theorem bound_call_interval (alt use : Bool) (v : PublicPrefixReplay.Observers) (rem : Paired)
    (delay : Schedule.Trace (RefFire compareRequests) fs (FirstCommSeed.state alt) r)
    (skip : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ ((Site.grid use).pos alt,(Site.grid use).neg alt)) :
    let p := (Site.grid use).pos alt
    let n := (Site.grid use).neg alt
    (∀ i j k, cell r p n i j = some [(Lineage.inserted (positive i) (negative use),
      Lineage.inserted (positive k) xBinder)] ↔ i = j ∧ k = i) ∧
    NestedSpreadReplay.Crosses r p n true (fun _ => ForkOperandReplay.reference v rem) := by
  dsimp only
  have loc := (RepeatedNewbornObservation.delayed_grid alt use delay skip).1
  exact ⟨owner_at_origin loc,RepeatedNewbornObservation.public_grid alt use v
    (ForkChildReference.extend (ForkOperandReplay.extend rem)) delay skip⟩

end S8S10.PortOrigin.RepeatedOperandInterval
