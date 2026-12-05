import S8S10.NativeLamCopyEnvironment
import S8S10.NativeLamPathEnvironment

/-! Dynamic lambda-frame pairing for a selected terminal binder. Repeated
    old owners may pair with different new owners at different positions. -/
namespace S8S10.PortOrigin.NativeLamFramePositions

open NativeBalancedFanRead (positions)

abbrev Frames := List (Nat × Nat)

/-- Each frame occurrence agrees on whether it is the selected terminal
    binder. This is query-specific and is not a function on owner IDs. -/
def Selected (frames : Frames) (old new : Nat) : Prop :=
  ∀ pair ∈ frames, pair.1 = old ↔ pair.2 = new

/-- An actual lambda pair extends the dynamic frame stack when its two
    owners agree on membership in this selected terminal query. -/
theorem Selected.cons (selected : Selected frames old new)
    (head : left = old ↔ right = new) : Selected ((left,right) :: frames) old new := by
  intro pair member
  rcases List.mem_cons.mp member with rfl | member
  · exact head
  · exact selected pair member

/-- Paired occurrences preserve the full list of the selected binder's
    lexical positions, including empty or ambiguous lookup. -/
theorem positions_eq (selected : Selected frames old new) :
    positions (frames.map Prod.fst) old = positions (frames.map Prod.snd) new :=
  NativeLamCopyEnvironment.positions_eq (NativeLamCopyEnvironment.of_pairs frames selected)

/-- Successful selected lookup preserves its exact de Bruijn index. The
    hypothesis is about per-frame owner membership, not reader results. -/
theorem singleton_iff (selected : Selected frames old new) :
    positions (frames.map Prod.fst) old = [i] ↔
      positions (frames.map Prod.snd) new = [i] := by
  rw [positions_eq selected]

/-- A specified paired frame is uniquely selected when its owners occur
    nowhere else in the respective frame stacks. Other old owners may repeat
    with different new partners; neither a global renaming nor Nodup is used. -/
theorem selected_frame_positions (before after : Frames) (old new : Nat)
    (oldBefore : old ∉ before.map Prod.fst) (oldAfter : old ∉ after.map Prod.fst)
    (newBefore : new ∉ before.map Prod.snd) (newAfter : new ∉ after.map Prod.snd) :
    positions ((before ++ (old,new) :: after).map Prod.fst) old = [before.length] ∧
    positions ((before ++ (old,new) :: after).map Prod.snd) new = [before.length] := by
  constructor
  · simpa only [List.map_append,List.map_cons,List.length_map] using
      NativeLamChainEnvironment.prefix_positions oldBefore oldAfter
  · simpa only [List.map_append,List.map_cons,List.length_map] using
      NativeLamChainEnvironment.prefix_positions newBefore newAfter

/-- The two old occurrences of owner 6 are different dynamic frames. -/
def deltaKFrames : Frames := [(6,13),(9,9),(6,12)]

theorem deltaK_selected : Selected deltaKFrames 9 9 := by
  intro pair member
  simp only [deltaKFrames,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

/-- Both actual example environments select owner 9 at exact index one. -/
theorem deltaK_positions : positions [6,9,6] 9 = [1] ∧ positions [13,9,12] 9 = [1] := by
  exact selected_frame_positions [(6,13)] [(6,12)] 9 9
    (by decide) (by decide) (by decide) (by decide)

/-- A static renaming of old owner IDs cannot represent these frame pairs. -/
theorem deltaK_not_owner_function : ¬ ∃ rename : Nat → Nat,
    [6,9,6].map rename = [13,9,12] := by
  rintro ⟨rename,agree⟩
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at agree
  omega

end S8S10.PortOrigin.NativeLamFramePositions
