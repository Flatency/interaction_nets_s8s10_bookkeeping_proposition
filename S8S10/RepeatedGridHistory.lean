import S8S10.RepeatedBinderHistory

namespace S8S10.PortOrigin.RepeatedGridHistory
open Development (Mark)
open RepeatedBinderHistory (positive negative expected window Exposes)

/-- The front created at COMM names a copied binder. The front created at
    the application names the occurrence at its function or argument socket.
    Resolve the latter's lexical owner within its saved lambda and compare
    the two actual binder marks; local paths alone coincide across calls. -/
def wires (moves : List Source.Addr) (use : Bool) (pos neg : Mark) :
    Option (List RepeatedBinderHistory.Wire) := do
  let binder ← window moves pos
  let target ← RepeatedSource.markAt binder.term []
  let body ← window moves neg
  let ws ← RepeatedBinderHistory.wires moves neg (negative use)
  return ws.filter fun w => RepeatedSource.markAt body.term w.binder == some target

theorem source_wires (seen : Exposes moves) (use i j : Bool) :
    wires moves use (positive i) (positive j) =
      some (if i == j then [expected j use] else []) := by
  obtain ⟨left, hl⟩ := Option.isSome_iff_exists.mp (seen i)
  obtain ⟨right, hr⟩ := Option.isSome_iff_exists.mp (seen j)
  have target := (RepeatedBinderHistory.window_marks hl use).1
  have owner := (RepeatedBinderHistory.window_marks hr use).1
  unfold wires
  rw [hl, hr, RepeatedBinderHistory.source_wires seen j use]
  dsimp only [Option.bind_some, Bind.bind, Option.bind]
  rw [target]
  change some ([expected j use].filter fun _ =>
      RepeatedSource.markAt right.term [] == some (RepeatedRecognition.callKey i).binder) = _
  rw [owner]
  cases i <;> cases j <;> rfl

end S8S10.PortOrigin.RepeatedGridHistory
