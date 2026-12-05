import S8S10.NativeLamDynamicFrames
import S8S10.NativeRetainedFanNamesCore

namespace S8S10.PortOrigin.NativeLamDynamicFrames

open NativeLamFramePositions (Frames)
open NativeBalancedFanRead (rawMove rawRead positions)
open NativeRetainedFanNames (labelKey)

/-- Successful actual reading of the copied old binder identifies one
    unique dynamic frame and derives its exact index. No index agreement,
    frame Choice, validity, or successful new read is assumed. -/
theorem actual_binder_frame_split {r : RefState} {f : Frame} {frames : Frames}
    (layer : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,next))
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term) :
    ∃ before after new,
      frames = before ++ (f.positiveId,new) :: after ∧
      f.positiveId ∉ before.map Prod.fst ∧
      f.positiveId ∉ after.map Prod.fst ∧
      term = .var before.length := by
  obtain ⟨i,found,termEq⟩ := NativeLamPathEnvironment.binder_singleton layer hit
  have countOne : (frames.map Prod.fst).count f.positiveId = 1 := by
    rw [← NativeLamPathEnvironment.positions_length_count,found]
    rfl
  have member : f.positiveId ∈ frames.map Prod.fst :=
    List.count_pos_iff.mp (by omega)
  obtain ⟨⟨old,new⟩,inside,same⟩ := List.mem_map.mp member
  change old = f.positiveId at same
  subst old
  obtain ⟨before,after,split⟩ := List.mem_iff_append.mp inside
  have atSplit : positions (before.map Prod.fst ++ f.positiveId :: after.map Prod.fst)
      f.positiveId = [i] := by
    simpa only [split,List.map_append,List.map_cons] using found
  obtain ⟨beforeAway,afterAway,index⟩ := NativeLamPathEnvironment.prefix_positions_iff.mp atSplit
  have index' : i = before.length := by simpa only [List.length_map] using index
  exact ⟨before,after,new,split,beforeAway,afterAway,termEq.trans (congrArg Term.var index')⟩

end S8S10.PortOrigin.NativeLamDynamicFrames
