import S8S10.NativeLamBalancedFrontWitness
import S8S10.NativeLamFanTrace
import S8S10.NativeLamFanWord

/-! An actual closed-source instance of the marked-word boundary. The body
read is inherited from the complete old root execution; event extraction
and marker preservation have no successful target-read premise. -/
namespace S8S10.PortOrigin.NativeLamMarkerWitness

open NativeLamBalancedFrontWitness
open NativeBalancedFanRead (rawRead)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)
open NativeLamFanEvents (Event)
open NativeLamFanTrace (Events)
open NativeLamFanWord (Marked Balanced)
open FanContext (Context push)

def bodyPoint (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[6,10+b.toNat],(.port 6 2,push (some requestKey) b ctx)⟩

/-- The old root really enters this body with the displayed lexical frame
and request context. Both application branches have the same construction. -/
theorem root_to_body (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [6,10+b.toNat] (bodyPoint b ctx) := by
  refine .follow (ctx := ctx) (e := .port 0 0) rfl ?_
  cases b
  · refine .app_fn rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl
  · refine .app_arg rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl

/-- Success is obtained from the actual whole-root read and its descendant
trace; no terminal request-head equation is used to establish this fact. -/
theorem body_readable (b : Bool) (ctx : Context Key) :
    ∃ fuel term, rawRead s5.net (labelKey s5) fuel [6,10+b.toNat]
      (push (some requestKey) b ctx) (.port 6 2) = some term :=
  (root_to_body b ctx).readable (root_read ctx)

def word (b : Bool) : List Event :=
  [.pop,.idle,.idle,.push b,.pop,.idle,.push b]

/-- Events are extracted by the constructors from the actual inspected
mates, tags and keys, rather than supplied as stack-effect assumptions. -/
theorem body_events (b : Bool) (ctx : Context Key) :
    Events s5.net (labelKey s5) (some requestKey)
      (bodyPoint b ctx) [18+b.toNat] (word b) (binderPoint b ctx) := by
  cases b
  · refine .follow (outer_pop false ctx) ?_
    refine .app_arg rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow (local_push false ctx) ?_
    refine .follow (local_pop false ctx) ?_
    refine .app_arg rfl ?_
    exact .follow (final_push false ctx) .refl
  · refine .follow (outer_pop true ctx) ?_
    refine .app_arg rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow (local_push true ctx) ?_
    refine .follow (local_pop true ctx) ?_
    refine .app_arg rfl ?_
    exact .follow (final_push true ctx) .refl

/-- Two structural marker-restoration intervals suffice. The word starts
with a pop, so a depth-zero Dyck check would reject this valid instance. -/
theorem word_marked (b : Bool) : Marked b (word b) :=
  .append (.restore (Balanced.idle (Balanced.idle Balanced.nil)))
    (.restore (Balanced.idle Balanced.nil))

def f5 := frameOf oracle s5 6 13 .lam .dupNeg
def s6 := advance s5 6 13 .lam .dupNeg

theorem fire5 : RefFire oracle s5 f5 s6 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem copy_action : f5.action = NativeLamCopyPorts.lambdaCopy := rfl

end S8S10.PortOrigin.NativeLamMarkerWitness
