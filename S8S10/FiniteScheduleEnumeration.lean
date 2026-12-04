import S8S10.NativeCoverageTree

namespace S8S10.PortOrigin.FiniteScheduleEnumeration

open NativeCoverageTree (next next_fire)
open Schedule (Trace)

/-- Enumerate chronological frame lists up to the horizon, retaining the
    full native history at each recursive call, also for nonempty seeds. -/
def prefixes (o : Oracle) (seed : RefState) : Nat → List (List Frame)
  | 0 => [[]]
  | h+1 => [] :: (First.moves seed.net).flatMap fun m =>
      (prefixes o (next o seed m) h).map (frameOf o seed m.i m.j m.a m.b :: ·)

theorem fire_iff : RefFire o r f u ↔ ∃ m ∈ First.moves r.net,
    f = frameOf o r m.i m.j m.a m.b ∧ u = next o r m := by
  constructor
  · intro edge
    cases edge with
    | @fire i j a b rhs active rule =>
      exact ⟨⟨i,j,a,b⟩,(First.mem_moves ..).mpr active,rfl,by simp [next,rule]⟩
  · rintro ⟨m,hm,rfl,rfl⟩
    exact next_fire hm

theorem mem_prefixes_iff : fs ∈ prefixes o seed h ↔
    ∃ u, Trace (RefFire o) fs seed u ∧ fs.length ≤ h := by
  induction h generalizing seed fs with
  | zero =>
    constructor
    · intro mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,.nil,Nat.le_refl 0⟩
    · rintro ⟨u,path,len⟩
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
      exact .head _
  | succ h ih =>
    constructor
    · intro mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_,.nil,Nat.zero_le _⟩
      · obtain ⟨m,enabled,entry⟩ := List.mem_flatMap.mp later
        obtain ⟨rest,found,rfl⟩ := List.mem_map.mp entry
        obtain ⟨u,tail,len⟩ := ih.mp found
        exact ⟨u,.cons (next_fire enabled) tail,Nat.succ_le_succ len⟩
    · rintro ⟨u,path,len⟩
      cases path with
      | nil => exact .head _
      | cons edge tail =>
        obtain ⟨m,enabled,rfl,rfl⟩ := fire_iff.mp edge
        exact .tail _ (List.mem_flatMap.mpr ⟨m,enabled,List.mem_map.mpr
          ⟨_,ih.mpr ⟨_,tail,Nat.le_of_succ_le_succ len⟩,rfl⟩⟩)

end S8S10.PortOrigin.FiniteScheduleEnumeration
