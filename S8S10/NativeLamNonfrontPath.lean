import S8S10.NativeLamNonfrontKeys
import S8S10.NativeLamFanBodyRead

/-! Actual finite reader descent preserves a non-front request stack until
the request node itself is entered. The exclusion of that node is explicit;
it is not inferred here from polarity, compiled reachability or read success. -/
namespace S8S10.PortOrigin.NativeLamNonfrontPath

open NativeBalancedFanRead (rawMove action setStack)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open FanContext (Context push)

private theorem action_other [DecidableEq K] (away : key ≠ req)
    (tag : Tag) (n slot : Nat) (ctx : Context K) :
    (action (some (tag,key)) n slot ctx).2 req = ctx req := by
  cases tag <;> rcases slot with _ | _ | _ | slot <;> try rfl
  all_goals try simp [action,push,Ne.symm away]
  cases hit : ctx key with
  | nil => rfl
  | cons b tail => simp [setStack,Ne.symm away]

/-- The actual history decoder rules out this key on every other resident.
Consequently a reader move through any other node preserves the complete
request stack, even when that other node is a positive or negative fan. -/
theorem retained_request_stack
    (target : record r req .dupNeg = some tree) (decoded : fork tree = some (q,false))
    (mate : Readback.mate r.net e = some (.port n slot)) (away : n ≠ req)
    (ctx : Context (Option ForkKey)) :
    (rawMove r.net (labelKey r) e ctx).2 (some q) = ctx (some q) := by
  simp only [rawMove,mate]
  cases found : Readback.label r.net n with
  | none => rfl
  | some tag =>
    exact action_other (NativeLamNonfrontKeys.other_labelKey_ne target decoded away) tag n slot ctx

abbrev Cursor := Endpoint × Context (Option ForkKey)

/-- The recursive entrance selected by one actual reader view. An application
has two possible descendants because its executable read visits both children. -/
inductive Child : Readback.View → Endpoint → Prop where
  | follow : Child (.follow e) e
  | lam : Child (.abstraction n) (.port n 2)
  | app_fn : Child (.application fn arg) fn
  | app_arg : Child (.application fn arg) arg

/-- One real recursive reader descent. Its next context is exactly the
context returned by rawMove; there is no independent choice of stack.
The node exclusion concerns the mate inspected at this step, not the cursor ID. -/
inductive Descend (r : RefState) (req : Nat) : Cursor → Cursor → Prop where
  | step (mate : Readback.mate r.net e = some (.port n slot)) (away : n ≠ req)
      (move : rawMove r.net (labelKey r) e ctx = (view,next)) (child : Child view out) :
      Descend r req (e,ctx) (out,next)

/-- A finite reflexive-transitive sequence of actual recursive reader steps,
all of whose inspected mates differ from the protected request node. -/
inductive Path (r : RefState) (req : Nat) : Cursor → Cursor → Prop where
  | refl : Path r req p p
  | cons (head : Descend r req p mid) (tail : Path r req mid last) : Path r req p last

/-- A real recursive child step preserves the entire protected stack. -/
theorem Descend.stack (path : Descend r req p z)
    (target : record r req .dupNeg = some tree) (decoded : fork tree = some (q,false)) :
    z.2 (some q) = p.2 (some q) := by
  cases path with
  | @step e n slot ctx view next out mate away move child =>
    have same := retained_request_stack target decoded mate away ctx
    simpa only [move] using same

/-- Finite descent preserves the complete request stack, not merely its head. -/
theorem Path.stack (path : Path r req p z)
    (target : record r req .dupNeg = some tree) (decoded : fork tree = some (q,false)) :
    z.2 (some q) = p.2 (some q) := by
  induction path with
  | refl => rfl
  | cons head tail ih => exact ih.trans (head.stack target decoded)

/-- The branch pushed at the actual body entrance remains the exposed head
along every such path, for every preexisting tail. -/
theorem Path.selected (path : Path r req (e,push (some q) b ctx) z)
    (target : record r req .dupNeg = some tree) (decoded : fork tree = some (q,false)) :
    z.2 (some q) = b :: ctx (some q) := by
  simpa only [push,if_pos rfl] using path.stack target decoded

/-- A different request head cannot arise from these real reader steps.
This excludes arbitrary local contexts; paths entering the request itself
are intentionally outside the statement. -/
theorem Path.no_wrong_head (path : Path r req (e,push (some q) b ctx) z)
    (target : record r req .dupNeg = some tree) (decoded : fork tree = some (q,false)) :
    ∀ tail, z.2 (some q) ≠ (!b) :: tail := by
  intro tail wrong
  have same := List.cons.inj ((path.selected target decoded).symm.trans wrong)
  cases b <;> cases same.1

end S8S10.PortOrigin.NativeLamNonfrontPath
