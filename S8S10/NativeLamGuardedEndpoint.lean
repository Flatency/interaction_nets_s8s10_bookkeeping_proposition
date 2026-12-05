import S8S10.NativeLamEventSurvival
import S8S10.NativeLamObservedGeometry

/-! Endpoint guards follow automatically along nonempty guarded reader
prefixes. Each actual recursive child is a port of the inspected mate;
Clear already excludes that mate from the two consumed owners. -/
namespace S8S10.PortOrigin.NativeLamEventSurvival

open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open NativeLamNonfrontPath (Child)

/-- Every actual recursive child of a clear layer avoids the active pair.
The result uses the inspected physical mate, not an assumption about the
returned endpoint or a successful whole read. -/
theorem Clear.child_away (clear : Clear r f e)
    (move : rawMove r.net (labelKey r) e ctx = (view,next))
    (child : Child view out) : out.away f.positiveId f.negativeId := by
  obtain ⟨_,n,slot,_,mate,_,hp,hn⟩ := clear
  obtain ⟨childSlot,rfl⟩ := NativeLamObservedGeometry.raw_child_port mate move child
  exact ⟨hp,hn⟩

/-- A guarded path preserves endpoint exclusion; the initial condition is
only used by a reflexive path. Every proper step supplies the next guard
from its own inspected mate. -/
theorem Guarded.end_away (path : Guarded r f target p owners word z)
    (initial : p.cursor.1.away f.positiveId f.negativeId) :
    z.cursor.1.away f.positiveId f.negativeId := by
  revert initial
  induction path with
  | refl => exact fun initial => initial
  | follow clear move _ ih => exact fun _ => ih (clear.child_away move .follow)
  | lam clear move _ ih => exact fun _ => ih (clear.child_away move .lam)
  | app_fn clear move _ ih => exact fun _ => ih (clear.child_away move .app_fn)
  | app_arg clear move _ ih => exact fun _ => ih (clear.child_away move .app_arg)

/-- A nonempty guarded event prefix needs no additional terminal endpoint
guard. Its first real descent establishes the guard for the remaining path.
No firing, well-formedness, read-success or whole-tree hypothesis is added. -/
theorem Guarded.end_away_of_nonempty (path : Guarded r f target p owners word z)
    (nonempty : word ≠ []) : z.cursor.1.away f.positiveId f.negativeId := by
  cases path with
  | refl => exact (nonempty rfl).elim
  | follow clear move tail => exact tail.end_away (clear.child_away move .follow)
  | lam clear move tail => exact tail.end_away (clear.child_away move .lam)
  | app_fn clear move tail => exact tail.end_away (clear.child_away move .app_fn)
  | app_arg clear move tail => exact tail.end_away (clear.child_away move .app_arg)

end S8S10.PortOrigin.NativeLamEventSurvival
