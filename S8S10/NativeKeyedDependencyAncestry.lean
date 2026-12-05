import S8S10.NativeKeyedCutDependency

namespace S8S10.PortOrigin.NativeKeyedCutDependency
open NativeKeyedBodyHeads (Descends)
open NativeBalancedFanRead (positions)

private theorem env_sublist (path : Descends m env ctx e targetEnv targetCtx q) :
    env.Sublist targetEnv := by
  induction path with
  | here => exact .refl _
  | lam step tail ih => exact (List.Sublist.cons _ (.refl _)).trans ih
  | fn step tail ih | arg step tail ih | follow step tail ih => exact ih

private theorem positions_cons (n x : Nat) (env : List Nat) :
    positions (x :: env) n = (if x = n then [0] else []) ++ (positions env n).map Nat.succ := by
  unfold positions
  rw [List.zipIdx_cons,List.zipIdx_succ,List.filterMap_cons,List.filterMap_map,List.map_filterMap]
  by_cases eq : x = n <;> simp [eq,Function.comp_def]

private theorem count_positions (env : List Nat) (n : Nat) :
    (positions env n).length = env.count n := by
  induction env with
  | nil => rfl
  | cons x xs ih =>
    rw [positions_cons,List.length_append,List.length_map,ih]
    by_cases eq : x = n
    · subst x; simp [Nat.add_comm]
    · simp [eq]

/-- Only the selected owner's successful singleton lookup is used.
Other physical binder IDs in the environment may repeat. -/
theorem strict_count (found : positions env owner = [idx]) : env.count owner = 1 := by
  rw [← count_positions,found]
  rfl

/-- Every actual keyed path to an already-present singleton owner yields
a contextual dependency. Each newly introduced ancestor frame also yields
its own dependency at its actual entry stack, together with that root path.
No ordinary read, global Nodup, target reading or head-insensitivity premise. -/
theorem path_dependencies
    (path : Descends m env ctx e targetEnv targetCtx q)
    (binder : (m q targetCtx).1 = .binder owner)
    (single : targetEnv.count owner = 1) (outer : owner ∈ env) :
    (∃ fuel, Needs m owner fuel ctx e) ∧
      ∀ n ∈ targetEnv, n ∉ env →
        ∃ fuel atEnv atCtx, Descends m env ctx e atEnv atCtx (.port n 2) ∧
          Needs m owner fuel atCtx (.port n 2) := by
  induction path with
  | here =>
    refine ⟨⟨1,.binder (next := (m _ _).2) (Prod.ext binder rfl)⟩,?_⟩
    intro n mem absent
    exact (absent mem).elim
  | @lam e ctx next n env targetEnv targetCtx q step tail ih =>
    have bound := (env_sublist tail).count_le (a := owner)
    have positive := List.count_pos_iff.mpr outer
    have different : n ≠ owner := by
      intro eq
      subst n
      simp only [List.count_cons_self] at bound
      omega
    obtain ⟨⟨fuel,need⟩,added⟩ := ih binder single (.tail _ outer)
    refine ⟨⟨fuel+1,.lam step different need⟩,?_⟩
    intro n' mem absent
    by_cases same : n' = n
    · subst n'
      exact ⟨fuel,n::env,next,.lam step .here,need⟩
    · obtain ⟨k,atEnv,atCtx,route,dep⟩ := added n' mem
        (by simpa only [List.mem_cons,not_or] using And.intro same absent)
      exact ⟨k,atEnv,atCtx,.lam step route,dep⟩
  | fn step tail ih =>
    obtain ⟨⟨fuel,need⟩,added⟩ := ih binder single outer
    refine ⟨⟨fuel+1,.fn step need⟩,?_⟩
    intro n mem absent
    obtain ⟨k,atEnv,atCtx,route,dep⟩ := added n mem absent
    exact ⟨k,atEnv,atCtx,.fn step route,dep⟩
  | arg step tail ih =>
    obtain ⟨⟨fuel,need⟩,added⟩ := ih binder single outer
    refine ⟨⟨fuel+1,.arg step need⟩,?_⟩
    intro n mem absent
    obtain ⟨k,atEnv,atCtx,route,dep⟩ := added n mem absent
    exact ⟨k,atEnv,atCtx,.arg step route,dep⟩
  | follow step tail ih =>
    obtain ⟨⟨fuel,need⟩,added⟩ := ih binder single outer
    refine ⟨⟨fuel+1,.follow step need⟩,?_⟩
    intro n mem absent
    obtain ⟨k,atEnv,atCtx,route,dep⟩ := added n mem absent
    exact ⟨k,atEnv,atCtx,.follow step route,dep⟩

/-- Direct adapter from the actual selected cut test. The existing
singleton indexed observation supplies the only uniqueness used above. -/
theorem cut_dependencies [DecidableEq K] {key : Nat → Tag → K}
    (path : Descends (NativeBalancedFanRead.rawMove g key) (i::Γ) ctx e
      (locals ++ i::Γ) other q)
    (cut : NativeKeyedBetaBody.isCut g key i Γ locals other q = true) :
    (∃ fuel, Needs (NativeBalancedFanRead.rawMove g key) i fuel ctx e) ∧
      ∀ n ∈ locals, n ∉ i::Γ →
        ∃ fuel atEnv atCtx,
          Descends (NativeBalancedFanRead.rawMove g key) (i::Γ) ctx e atEnv atCtx (.port n 2) ∧
          Needs (NativeBalancedFanRead.rawMove g key) i fuel atCtx (.port n 2) := by
  unfold NativeKeyedBetaBody.isCut at cut
  cases head : (NativeBalancedFanRead.rawMove g key q other).1 <;> simp only [head] at cut
  all_goals try contradiction
  rename_i owner
  have found : positions (locals ++ i::Γ) owner = [locals.length] := by simpa using cut
  obtain rfl := NativeKeyedBetaBody.cut_owner found
  obtain ⟨need,added⟩ := path_dependencies path head (strict_count found) (.head _)
  exact ⟨need,fun n mem absent => added n (List.mem_append_left _ mem) absent⟩

end S8S10.PortOrigin.NativeKeyedCutDependency
