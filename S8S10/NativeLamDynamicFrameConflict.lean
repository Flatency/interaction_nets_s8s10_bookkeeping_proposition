import S8S10.NativeLamDynamicFrames

namespace S8S10.PortOrigin.NativeLamDynamicFrames

open NativeLamFramePositions (Frames)
open NativeLamCopyPorts (lambdaCopy)

/-- Under this terminal query's Choice, the opposite freshly allocated
    lambda does not occur in the new frame stack. This is a local lexical
    fact; it does not assert that an opposite request head is root-reachable. -/
theorem opposite_absent (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (choice : Choice f frames b) :
    f.before.nextId + (!b).toNat ∉ frames.map Prod.snd := by
  intro member
  obtain ⟨⟨old,new⟩,inside,same⟩ := List.mem_map.mp member
  have paired := valid (old,new) inside
  cases paired with
  | kept live hp hn => exact resident_ne_copy edge act live (!b) same
  | copied c =>
    have chosen := choice (f.positiveId,f.before.nextId+c.toNat) inside rfl
    have wrong := chosen.symm.trans same
    cases b <;> simp at wrong

/-- When the old owner occurs in just the displayed frame, Choice reduces
    to the branch equation for that frame. The other old owners may repeat;
    no static renaming or uniqueness of the whole environment is required. -/
theorem choice_unique_frame (before after : Frames)
    (beforeAway : f.positiveId ∉ before.map Prod.fst)
    (afterAway : f.positiveId ∉ after.map Prod.fst) :
    Choice f (before ++ (f.positiveId,new) :: after) b ↔
      new = f.before.nextId+b.toNat := by
  constructor
  · intro choice
    exact choice (f.positiveId,new) (by simp) rfl
  · intro chosen ⟨old,next⟩ member same
    rcases List.mem_append.mp member with left | right
    · exact False.elim (beforeAway (List.mem_map.mpr ⟨(old,next),left,same⟩))
    · rcases List.mem_cons.mp right with eq | right
      · cases eq
        exact chosen
      · exact False.elim (afterAway (List.mem_map.mpr ⟨(old,next),right,same⟩))

end S8S10.PortOrigin.NativeLamDynamicFrames
