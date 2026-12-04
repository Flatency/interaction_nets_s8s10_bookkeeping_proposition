import S8S10.RepeatedBinderOffspring
import S8S10.NativeLamOrigin

namespace S8S10.PortOrigin.CopyChainFrameLabels

open RepeatedEveryPrefix (sourceInput)
open RepeatedRecognition (atBirth atBirth_layout callKey)
open RepeatedBinderOffspring (copiedFork)

private theorem fire_past (fire : RefFire o r f u) : u.past = f :: r.past := by
  cases fire
  rfl

/-- The selected COMM row produces its fork in the recorded successor. -/
theorem fork_after_comm {f : Frame}
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial ⟨f.before, older⟩)
    (fire : RefFire o' ⟨f.before, older⟩ f u)
    (hm : RepeatedBinderPorts.matches ⟨f.before, older⟩ f.positiveId f.negativeId = true)
    (comm : f.action = actionOf .dupPos .dupNeg false) (i : Bool) :
    (Lineage.history sourceInput (f :: older)).lookup (f.before.nextId + i.toNat) =
      some (.fork (copiedFork i)) := by
  have born := (RepeatedBinderOffspring.offspring pre fire hm comm i).1
  rwa [fire_past fire] at born

set_option linter.unusedVariables false in
/-- Read the label allocated at the binder or body front by the physical
    LAM spread. Its two input labels and the native patch determine the
    request, anchor and side of the newly allocated front. The prefix
    parameter is retained for existing callers. -/
theorem front_after_spread {f : Frame}
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial ⟨f.before, older⟩)
    (fire : RefFire o' ⟨f.before, older⟩ f u) (birth : atBirth f p n)
    (hp : (Lineage.history sourceInput older).lookup f.positiveId = some (.syntax (callKey i).object))
    (hn : (Lineage.history sourceInput older).lookup f.negativeId = some (.fork (copiedFork i)))
    (side : Polarity) :
    (Lineage.history sourceInput (f :: older)).lookup (if side = .pos then p else n) =
      some (.front (copiedFork i) (some ((callKey i).object, if side = .pos then .binder else .body))) := by
  obtain ⟨ha, ht, rfl, rfl⟩ := atBirth_layout.mp birth
  cases side with
  | pos =>
    have h := NativeLamOrigin.front_label fire ha ht hp hn rfl .binder
    rwa [fire_past fire] at h
  | neg =>
    have h := NativeLamOrigin.front_label fire ha ht hp hn rfl .body
    rwa [fire_past fire] at h

end S8S10.PortOrigin.CopyChainFrameLabels
