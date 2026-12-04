import S8S10.NativeKeyedReadCore

/-! The lexical boundary for comparing a selected lambda-copy branch.
No global map from an old owner to both new owners is assumed. -/
namespace S8S10.PortOrigin.NativeLamCopyEnvironment

open NativeBalancedFanRead (positions decode)
open FanContext (Context)

/-- The two environments mark exactly the same de Bruijn positions for the
selected old and new owners. Other owners may differ, and no global injective
renaming is required. This condition must be established for the selected
branch; physical copying alone does not establish it. -/
def IndexedOwner (old new : Nat) (env env' : List Nat) : Prop :=
  env.map (fun n => n == old) = env'.map (fun n => n == new)

private def markedPositions (marks : List Bool) : List Nat :=
  marks.zipIdx.filterMap fun (hit,i) => if hit then some i else none

private theorem positions_mask (env : List Nat) (n : Nat) :
    positions env n = markedPositions (env.map (fun x => x == n)) := by
  simp [positions,markedPositions,List.zipIdx_map,List.filterMap_map,Function.comp_def]

/-- Exact equality of the complete position lists also preserves the reader's
failure when an owner is absent or occurs more than once. -/
theorem positions_eq (related : IndexedOwner old new env env') :
    positions env old = positions env' new := by
  rw [positions_mask,positions_mask,related]

/-- A pointwise association suffices precisely when it preserves whether
an entry denotes the selected owner, at every environment position. -/
theorem of_pairs (pairs : List (Nat × Nat))
    (related : ∀ p ∈ pairs, p.1 = old ↔ p.2 = new) :
    IndexedOwner old new (pairs.map Prod.fst) (pairs.map Prod.snd) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    have same := related p (by simp)
    have mark : (p.1 == old) = (p.2 == new) := by
      by_cases h : p.1 = old
      · simp [h,same.mp h]
      · have hn : p.2 ≠ new := fun eq => h (same.mpr eq)
        exact (beq_eq_false_iff_ne.mpr h).trans (beq_eq_false_iff_ne.mpr hn).symm
    have tail := ih (fun q hq => related q (by simp [hq]))
    simpa only [IndexedOwner,List.map_cons,mark] using congrArg (List.cons (p.2 == new)) tail

/-- Entering corresponding selected lambda bodies adds the same index zero
and shifts every earlier selected occurrence together. -/
theorem push_selected (related : IndexedOwner old new env env') :
    IndexedOwner old new (old :: env) (new :: env') := by
  simpa only [IndexedOwner,List.map_cons,beq_self_eq_true] using congrArg (List.cons true) related

/-- An unrelated pair of enclosing owners preserves the selected positions
exactly when neither owner is the selected one. -/
theorem push_other (related : IndexedOwner old new env env')
    (left : outer ≠ old) (right : outer' ≠ new) :
    IndexedOwner old new (outer :: env) (outer' :: env') := by
  simpa only [IndexedOwner,List.map_cons,beq_eq_false_iff_ne.mpr left,
    beq_eq_false_iff_ne.mpr right] using congrArg (List.cons false) related

/-- A successful selected binder keeps its exact de Bruijn index, not merely
membership in the environment. -/
theorem selected_index (related : IndexedOwner old new env env') :
    positions env old = [i] ↔ positions env' new = [i] := by
  rw [positions_eq related]

/-- Local binder layers agree under the indexed environment relation. The
statement includes failed binder lookup and does not assert recursive body
agreement or equality of the two full readbacks. -/
theorem binder_layer [DecidableEq K] [DecidableEq L]
    {before : Endpoint → Context K → Readback.View × Context K}
    {after : Endpoint → Context L → Readback.View × Context L}
    (left : before e ctx = (.binder old,next))
    (right : after e' ctx' = (.binder new,next'))
    (related : IndexedOwner old new env env') (fuel fuel' : Nat) :
    NativeBalancedFanRead.decode before (fuel+1) env ctx e =
      NativeBalancedFanRead.decode after (fuel'+1) env' ctx' e' := by
  simp only [NativeBalancedFanRead.decode.eq_2,left,right,positions_eq related]

/-- Splitting two occurrences of one old owner across the two new branches
is not a valid indexed-owner association for either selected branch. -/
theorem split_occurrences (distinct : left ≠ right) :
    ¬ IndexedOwner old left [old,old] [left,right] := by
  simp [IndexedOwner,Ne.symm distinct]

end S8S10.PortOrigin.NativeLamCopyEnvironment
