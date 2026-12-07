import S8S10.NativeLamChainEnvironment

/-! A successful read of a selected binder rules out re-entering that same
    owner along an environment prefix. Successful reads of other binders do
    not imply this property. No path or position-equality premise is assumed. -/
namespace S8S10.PortOrigin.NativeLamPathEnvironment

open NativeBalancedFanRead (positions)
open FanContext (Context)

/-- The executable reader's position list counts all occurrences of the
    selected physical owner in the lexical environment. -/
theorem positions_length_count (env : List Nat) (owner : Nat) :
    (positions env owner).length = env.count owner := by
  calc
    (positions env owner).length =
        List.countP (fun p : Nat × Nat => p.1 == owner) env.zipIdx := by
      rw [positions,List.length_filterMap_eq_countP]
      congr 1
      funext ⟨x,i⟩
      by_cases same : x = owner <;> simp [same]
    _ = List.countP (fun n => n == owner) (env.zipIdx.map Prod.fst) :=
      (List.countP_map (p := fun n : Nat => n == owner)
        (f := Prod.fst) (l := env.zipIdx)).symm
    _ = env.count owner := by rw [List.zipIdx_map_fst]; rfl

/-- A selected binder introduced before a prefix is unique exactly when
    neither the prefix nor the older environment contains that owner.
    The de Bruijn index follows from success rather than being assumed. -/
theorem prefix_positions_iff :
    positions (pref ++ owner :: env) owner = [i] ↔
      owner ∉ pref ∧ owner ∉ env ∧ i = pref.length := by
  constructor
  · intro found
    have one : (pref ++ owner :: env).count owner = 1 := by
      rw [← positions_length_count,found]
      rfl
    simp only [List.count_append,List.count_cons_self] at one
    have beforeZero : pref.count owner = 0 := by omega
    have olderZero : env.count owner = 0 := by omega
    have before := List.count_eq_zero.mp beforeZero
    have older := List.count_eq_zero.mp olderZero
    exact ⟨before,older,((NativeLamChainEnvironment.prefix_positions_iff before).mp found).1⟩
  · rintro ⟨before,older,rfl⟩
    exact NativeLamChainEnvironment.prefix_positions before older

/-- A successful actual binder layer has one exact lexical position and
    reads the corresponding variable. The statement concerns this binder,
    not arbitrary successful reads from other kinds of reader layers. -/
theorem binder_singleton [DecidableEq K]
    {step : Endpoint → Context K → Readback.View × Context K}
    (layer : step e ctx = (.binder owner,next))
    (hit : NativeBalancedFanRead.decode step fuel env ctx e = some term) :
    ∃ i, positions env owner = [i] ∧ term = .var i := by
  cases fuel with
  | zero => simp [NativeBalancedFanRead.decode] at hit
  | succ fuel =>
    simp only [NativeBalancedFanRead.decode.eq_2,layer] at hit
    cases found : positions env owner with
    | nil => simp [found] at hit
    | cons i rest =>
      cases rest with
      | nil => exact ⟨i,rfl,by simpa [found] using hit.symm⟩
      | cons j tail => simp [found] at hit

/-- If the terminal actual layer successfully reads the owner already
    present before the prefix, every intervening lambda owner differs from
    it, and its older environment also contains no additional occurrence. -/
theorem actual_binder_success [DecidableEq K]
    {step : Endpoint → Context K → Readback.View × Context K}
    (layer : step e ctx = (.binder owner,next))
    (hit : NativeBalancedFanRead.decode step fuel (pref ++ owner :: env) ctx e = some term) :
    owner ∉ pref ∧ owner ∉ env ∧ term = .var pref.length := by
  obtain ⟨i,found,termEq⟩ := binder_singleton layer hit
  obtain ⟨before,older,rfl⟩ := prefix_positions_iff.mp found
  exact ⟨before,older,termEq⟩

end S8S10.PortOrigin.NativeLamPathEnvironment
