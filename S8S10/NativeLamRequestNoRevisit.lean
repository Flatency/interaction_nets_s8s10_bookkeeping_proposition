import S8S10.NativeLamReadTrace
import S8S10.NativeLamRequestGeometry

/-! Successful return to the active lambda's own binder excludes revisiting
its copy request. History isolation can then preserve the selected bit
without assuming request avoidance on each path step. -/
namespace S8S10.PortOrigin.NativeLamRequestNoRevisit

open NativeLamReadTrace (Trace)
open NativeRelationalRead (Point step read)
open NativeBalancedFanRead (rawMove rawRead)
open NativeRetainedFanNames (record labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamNonfrontPath (Path Child)
open LampingReadbackConstruction (fork)
open FanContext (push)

/-- The exact principal wire connects any recursive request visit to
another abstraction of the old owner. If that owner is absent from the
actual abstraction word and the trace ends at its binder, no request visit
is possible. No entry polarity or decoder flag is needed. -/
theorem request_avoiding (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (path : Trace (rawMove r.net (labelKey r)) p owners z)
    (absent : f.positiveId ∉ owners)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next)) :
    Path r f.negativeId p.cursor z.cursor := by
  revert absent terminal
  induction path with
  | refl => intro _ _; exact .refl
  | @follow p ctx e owners z move tail ih =>
    intro absent terminal
    obtain ⟨n,slot,mate⟩ := NativeLamRequestGeometry.raw_child_mate move Child.follow
    have away : n ≠ f.negativeId := by
      intro same
      subst n
      have exit := (NativeLamRequestGeometry.request_child edge act wf mate move Child.follow).2
      subst e
      exact tail.start_not_owner_abstraction absent terminal ctx
        (NativeLamRequestGeometry.request_principal edge act wf ctx)
    exact .cons (.step mate away move Child.follow) (ih absent terminal)
  | @lam p n ctx owners z move tail ih =>
    intro absent terminal
    obtain ⟨id,slot,mate⟩ := NativeLamRequestGeometry.raw_child_mate move Child.lam
    have away : id ≠ f.negativeId := by
      intro same
      subst id
      have impossible := (NativeLamRequestGeometry.request_child edge act wf mate move Child.lam).1
      cases impossible
    have before : f.positiveId ∉ owners := fun mem => absent (List.mem_append_left _ mem)
    exact .cons (.step mate away move Child.lam) (ih before terminal)
  | @app_fn p fn arg ctx owners z move tail ih =>
    intro absent terminal
    obtain ⟨n,slot,mate⟩ := NativeLamRequestGeometry.raw_child_mate move Child.app_fn
    have away : n ≠ f.negativeId := by
      intro same
      subst n
      have impossible := (NativeLamRequestGeometry.request_child edge act wf mate move Child.app_fn).1
      cases impossible
    exact .cons (.step mate away move Child.app_fn) (ih absent terminal)
  | @app_arg p fn arg ctx owners z move tail ih =>
    intro absent terminal
    obtain ⟨n,slot,mate⟩ := NativeLamRequestGeometry.raw_child_mate move Child.app_arg
    have away : n ≠ f.negativeId := by
      intro same
      subst n
      have impossible := (NativeLamRequestGeometry.request_child edge act wf mate move Child.app_arg).1
      cases impossible
    exact .cons (.step mate away move Child.app_arg) (ih absent terminal)

/-- Terminal successful lookup of the already-entered owner discharges the
symbolic no-revisit premise. No position equality, owner freshness or
per-step request exclusion is assumed. -/
theorem request_avoiding_of_binder_success
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (path : Trace (rawMove r.net (labelKey r)) p owners z)
    (initial : p.env = f.positiveId :: env)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next))
    (hit : read (rawMove r.net (labelKey r)) fuel z = some term) :
    Path r f.negativeId p.cursor z.cursor :=
  request_avoiding edge act wf path (path.no_owner_of_binder_success initial terminal hit) terminal

/-- Complete success at the path's starting point implies success at its
actual recursive descendant, so the terminal success need not be supplied
separately. The descendant must expose the same old owner binder. -/
theorem request_avoiding_of_readable_terminal
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (path : Trace (rawMove r.net (labelKey r)) p owners z)
    (initial : p.env = f.positiveId :: env)
    (hit : read (rawMove r.net (labelKey r)) fuel p = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next)) :
    Path r f.negativeId p.cursor z.cursor :=
  request_avoiding edge act wf path (path.no_owner_of_readable_terminal initial hit terminal) terminal

/-- For an actual reachable LAM-copy with a publicly decoded non-front
request, every actual path from a successful old body read to its copied
binder preserves the complete selected request stack. No Body/Shape,
no-revisit, per-fan key inequality or terminal stack-head premise is used. -/
theorem selected_at_binder (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (target : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false))
    (path : Trace (rawMove r.net (labelKey r))
      ⟨f.positiveId::env,(.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b ctx)⟩ owners z)
    (hit : rawRead r.net (labelKey r) fuel (f.positiveId::env)
      (push (labelKey r f.negativeId .dupNeg) b ctx) (.port f.positiveId 2) = some term)
    (terminal : step (rawMove r.net (labelKey r)) z = (.binder f.positiveId,next)) :
    z.cursor.2 (some q) = b :: ctx (some q) := by
  have avoiding := request_avoiding_of_readable_terminal edge act
    (reference_compiled_wellFormed closed pre) path rfl hit terminal
  have request := NativeLamNonfrontKeys.request_labelKey target decoded
  have plain : Path r f.negativeId (.port f.positiveId 2,push (some q) b ctx) z.cursor := by
    simpa only [request] using avoiding
  exact plain.selected target decoded

end S8S10.PortOrigin.NativeLamRequestNoRevisit
