import S8S10.NativeKeyedReadCore

/-! Exact lexical positions for an identity lambda body. The outer
    environments may have different lengths and unrelated other owners. -/
namespace S8S10.PortOrigin.NativeLamIdentityEnvironment

open NativeBalancedFanRead (positions)
open FanContext (Context)

private theorem filtered_empty (env : List Nat) (owner offset : Nat) :
    (env.zipIdx offset |>.filterMap fun (x,i) => if x = owner then some i else none) = [] ↔
      owner ∉ env := by
  induction env generalizing offset with
  | nil => simp
  | cons x xs ih =>
    by_cases same : x = owner
    · subst x
      simp
    · simp [same,ih,Ne.symm same]

/-- The selected innermost owner is unique exactly when it is absent from
    the outer environment. Its de Bruijn index is necessarily zero. -/
theorem head_positions_iff :
    positions (owner :: env) owner = [i] ↔ i = 0 ∧ owner ∉ env := by
  simp only [positions,List.zipIdx_cons,List.filterMap_cons]
  change (0 :: (env.zipIdx 1 |>.filterMap fun (x,j) => if x = owner then some j else none)) =
    [i] ↔ i = 0 ∧ owner ∉ env
  rw [List.cons.injEq,filtered_empty]
  exact and_congr eq_comm Iff.rfl

/-- An identity body's binder is at index zero, independently of the outer
    environment's length or its other owner names. -/
theorem head_positions (absent : owner ∉ env) :
    positions (owner :: env) owner = [0] := head_positions_iff.mpr ⟨rfl,absent⟩

/-- Old and copied identity binders have the same exact index list. Neither
    matching outer lengths nor a global association of owners is needed. -/
theorem identity_positions_eq (oldAbsent : old ∉ env) (newAbsent : new ∉ env') :
    positions (old :: env) old = positions (new :: env') new := by
  rw [head_positions oldAbsent,head_positions newAbsent]

/-- A successful binder layer under its own lambda forces absence from the
    outer environment and reads precisely de Bruijn zero. -/
theorem binder_success [DecidableEq K]
    {step : Endpoint → Context K → Readback.View × Context K}
    (layer : step e ctx = (.binder owner,next))
    (hit : NativeBalancedFanRead.decode step fuel (owner :: env) ctx e = some term) :
    term = .var 0 ∧ owner ∉ env := by
  cases fuel with
  | zero => simp [NativeBalancedFanRead.decode] at hit
  | succ fuel =>
    simp only [NativeBalancedFanRead.decode.eq_2,layer] at hit
    cases found : positions (owner :: env) owner with
    | nil => simp [found] at hit
    | cons i rest =>
      cases rest with
      | nil =>
        obtain ⟨rfl,absent⟩ := head_positions_iff.mp found
        exact ⟨by simpa [found] using hit.symm,absent⟩
      | cons j tail => simp [found] at hit

/-- Two actual identity-binder layers return the same variable at any
    positive fuels once each selected owner is fresh in its own outer env. -/
theorem binder_layers [DecidableEq K] [DecidableEq L]
    {before : Endpoint → Context K → Readback.View × Context K}
    {after : Endpoint → Context L → Readback.View × Context L}
    (left : before e ctx = (.binder old,next))
    (right : after e' ctx' = (.binder new,next'))
    (oldAbsent : old ∉ env) (newAbsent : new ∉ env') (fuel fuel' : Nat) :
    NativeBalancedFanRead.decode before (fuel+1) (old :: env) ctx e = some (.var 0) ∧
    NativeBalancedFanRead.decode after (fuel'+1) (new :: env') ctx' e' = some (.var 0) := by
  simp only [NativeBalancedFanRead.decode.eq_2,left,right,head_positions oldAbsent,head_positions newAbsent]
  exact ⟨trivial,trivial⟩

end S8S10.PortOrigin.NativeLamIdentityEnvironment
