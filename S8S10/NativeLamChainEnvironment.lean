import S8S10.NativeLamIdentityEnvironment

/-! Exact selected-binder positions beneath a chain of retained lambdas.
    Prefix owners need not be distinct from each other; only the selected
    owner is excluded from the prefix. -/
namespace S8S10.PortOrigin.NativeLamChainEnvironment

open NativeBalancedFanRead (positions)
open FanContext (Context)

private theorem positions_cons_other (away : x ≠ owner) :
    positions (x :: env) owner = (positions env owner).map Nat.succ := by
  simp only [positions,List.zipIdx_cons,List.filterMap_cons,if_neg away]
  rw [List.zipIdx_succ,List.filterMap_map,List.map_filterMap]
  congr 1
  funext ⟨y,i⟩
  by_cases same : y = owner <;> simp [same]

/-- The selected owner beneath an unrelated lambda prefix is unique exactly
    when it is absent from the outer environment. Its index is the prefix
    length, even when the prefix repeats other retained owners. -/
theorem prefix_positions_iff (prefixAway : owner ∉ pref) :
    positions (pref ++ owner :: env) owner = [i] ↔
      i = pref.length ∧ owner ∉ env := by
  induction pref generalizing i with
  | nil => simpa using NativeLamIdentityEnvironment.head_positions_iff
  | cons x xs ih =>
    have away : x ≠ owner := fun same => prefixAway (by simp [same])
    have rest : owner ∉ xs := fun hit => prefixAway (by simp [hit])
    simp only [List.cons_append,positions_cons_other away,List.map_eq_singleton_iff]
    constructor
    · rintro ⟨j,found,same⟩
      obtain ⟨rfl,absent⟩ := (ih rest).mp found
      exact ⟨by simpa using same.symm,absent⟩
    · rintro ⟨rfl,absent⟩
      exact ⟨xs.length,(ih rest).mpr ⟨rfl,absent⟩,rfl⟩

/-- The exact de Bruijn index after entering a retained lambda prefix. -/
theorem prefix_positions (prefixAway : owner ∉ pref) (outerAway : owner ∉ env) :
    positions (pref ++ owner :: env) owner = [pref.length] :=
  (prefix_positions_iff prefixAway).mpr ⟨rfl,outerAway⟩

/-- Only the selected-owner freshness and the number of intervening lambda
    frames must agree. Prefix names and outer environment lengths may differ. -/
theorem chain_positions_eq
    (oldPrefix : old ∉ pref) (newPrefix : new ∉ pref')
    (oldOuter : old ∉ env) (newOuter : new ∉ env')
    (lengths : pref.length = pref'.length) :
    positions (pref ++ old :: env) old = positions (pref' ++ new :: env') new := by
  rw [prefix_positions oldPrefix oldOuter,prefix_positions newPrefix newOuter,lengths]

/-- A successful actual binder layer derives the lexical freshness needed
    by a chain comparison and fixes the selected variable's exact index. -/
theorem binder_success [DecidableEq K]
    {step : Endpoint → Context K → Readback.View × Context K}
    (prefixAway : owner ∉ pref)
    (layer : step e ctx = (.binder owner,next))
    (hit : NativeBalancedFanRead.decode step fuel (pref ++ owner :: env) ctx e = some term) :
    term = .var pref.length ∧ owner ∉ env := by
  cases fuel with
  | zero => simp [NativeBalancedFanRead.decode] at hit
  | succ fuel =>
    simp only [NativeBalancedFanRead.decode.eq_2,layer] at hit
    cases found : positions (pref ++ owner :: env) owner with
    | nil => simp [found] at hit
    | cons i rest =>
      cases rest with
      | nil =>
        obtain ⟨rfl,absent⟩ := (prefix_positions_iff prefixAway).mp found
        exact ⟨by simpa [found] using hit.symm,absent⟩
      | cons j tail => simp [found] at hit

end S8S10.PortOrigin.NativeLamChainEnvironment
