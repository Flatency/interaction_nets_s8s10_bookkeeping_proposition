import S8S10.NativeLamRequestCut
import S8S10.NativeLamMarkedNotGuarded
import S8S10.NativeLamResidualSpine
import S8S10.NativeLamRequestResidual
import S8S10.NativeLamFrontCopyWitness

/-! The actual delta-K first cut adds a marker; its remaining old/new
reader suffixes consume that marker and restore the original root stack.
This is a concrete reachable regression, not a general word-algebra law. -/
namespace S8S10.PortOrigin.NativeLamDeltaKResidual

open NativeLamRequestRevisitWitness (s3 requestKey value rootPoint firstPoint terminalPoint
  first_request request_owner other_owner second_request first_dispatch second_dispatch)
open NativeLamFrontCopyWitness (f3 s4)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawMove rawRead positions setStack)
open NativeRelationalRead (Point)
open NativeLamFanEvents (Event)
open NativeLamFanTrace (Events)
open NativeLamReadSpine (Spine)
open NativeLamFanWord (run Balanced Marked)
open FanContext (Context push)

abbrev Key := Option LampingReadbackConstruction.ForkKey

def oldBody (ctx : Context Key) : Point Key :=
  ⟨[6],(.port 6 2,push (some requestKey) false ctx)⟩
def newBody (ctx : Context Key) : Point Key :=
  ⟨[12],(.port 15 0,push (some requestKey) false ctx)⟩
def newTerminal (ctx : Context Key) : Point Key := ⟨[13,9,12],(.port 10 2,ctx)⟩

def oldResidual : List Event := [.pop,.idle,.push true,.idle,.pop]
def newResidual : List Event := [.pop,.idle,.idle,.push true,.pop]
def newFullWord : List Event := [.idle,.idle,.push false,.pop,.idle,.idle,.push true,.pop]

private theorem pop_push (b : Bool) (ctx : Context Key) :
    setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey)) = ctx := by
  funext key
  by_cases same : key = some requestKey <;> simp [setStack,push,same]

private theorem old_pop (b : Bool) (ctx : Context Key) :
    rawMove s3.net (labelKey s3) (.port 6 2) (push (some requestKey) b ctx) =
      (.follow (.port 10 (if b then 2 else 1)),ctx) := by
  cases b
  · simpa only [pop_push] using first_dispatch ctx
  · simpa only [pop_push] using second_dispatch ctx

/-- The remaining old path re-enters owner 6, but queries binder 9. -/
theorem old_residual_events (ctx : Context Key) :
    Events s3.net (labelKey s3) (some requestKey)
      (oldBody ctx) [6,9] oldResidual (terminalPoint ctx) := by
  refine .follow (old_pop false ctx) ?_
  refine .lam (owners := [6]) (other_owner ctx) ?_
  refine .follow (second_request ctx) ?_
  refine .lam (owners := []) (request_owner _) ?_
  exact .follow (old_pop true ctx) .refl

/-- The corresponding actual new suffix enters retained owner 9 and fresh
owner 13. Its negative body front and retained positive front cancel. -/
theorem new_residual_events (ctx : Context Key) :
    Events s4.net (labelKey s4) (some requestKey)
      (newBody ctx) [13,9] newResidual (newTerminal ctx) := by
  refine .follow (NativeLamFrontCopyWitness.dispatch false ctx) ?_
  refine .lam (owners := [13]) (NativeLamFrontCopyWitness.middle_owner ctx) ?_
  refine .lam (owners := []) (NativeLamFrontCopyWitness.second_owner ctx) ?_
  refine .follow (NativeLamFrontCopyWitness.body_enter true ctx) ?_
  exact .follow (NativeLamFrontCopyWitness.dispatch true ctx) .refl

/-- The old suffix from the actual first request includes its push/lambda
prefix before the residual path displayed above. -/
theorem old_after_cut_events (ctx : Context Key) :
    Events s3.net (labelKey s3) (some requestKey)
      (firstPoint ctx) [6,9,6] ([.push false,.idle] ++ oldResidual) (terminalPoint ctx) :=
  .follow (first_request ctx)
    (.lam (owners := [6,9]) (request_owner _) (old_residual_events ctx))

/-- The new request splice reverses push/lambda into lambda/push. -/
theorem new_after_cut_events (ctx : Context Key) :
    Events s4.net (labelKey s4) (some requestKey)
      (firstPoint ctx) [13,9,12] ([.idle,.push false] ++ newResidual) (newTerminal ctx) :=
  .lam (owners := [13,9]) (NativeLamFrontCopyWitness.first_owner ctx)
    (.follow (NativeLamFrontCopyWitness.body_enter false ctx) (new_residual_events ctx))

theorem new_full_events (ctx : Context Key) :
    Events s4.net (labelKey s4) (some requestKey)
      (rootPoint ctx) [13,9,12] newFullWord (newTerminal ctx) :=
  .follow (NativeLamFrontCopyWitness.boundary ctx) (new_after_cut_events ctx)

/-- The exact first-cut data uses the already proved actual guarded demand
hop. No markedness of this cut is presumed. -/
def actualCut (ctx : Context Key) : NativeLamRequestCut.Cut s3 f3 (rootPoint ctx)
    [6,9,6] NativeLamMarkedNotGuarded.fullWord (terminalPoint ctx) where
  point := firstPoint ctx
  beforeOwners := []
  beforeWord := [.idle]
  afterOwners := [6,9,6]
  afterWord := [.push false,.idle] ++ oldResidual
  branch := false
  prefixPath := NativeLamMarkedNotGuarded.first_prefix_guarded ctx
  suffixPath := by
    have key : labelKey s3 f3.negativeId .dupNeg = some requestKey := rfl
    simpa only [key] using old_after_cut_events ctx
  words := rfl
  owners_eq := rfl
  away := by change (0 : Nat) ≠ 6 ∧ (0 : Nat) ≠ 11; decide
  fresh := by simp [firstPoint]
  mate := rfl

/-- The complete physical post-copy path also factors through the generic
actual-cut splice, followed by the independently verified residual path. -/
theorem new_full_events_from_cut (ctx : Context Key) :
    Events s4.net (labelKey s4) (some requestKey)
      (rootPoint ctx) [13,9,12] newFullWord (newTerminal ctx) := by
  have key : labelKey s3 f3.negativeId .dupNeg = some requestKey := rfl
  have prefixPath : Events s4.net (labelKey s4) (some requestKey)
      (rootPoint ctx) [12] [.idle,.idle,.push false] (newBody ctx) := by
    simpa only [key] using ((actualCut ctx).splice NativeLamChainWitness.closed
      NativeLamRequestRevisitWitness.pre3 NativeLamFrontCopyWitness.fire3
      NativeLamFrontCopyWitness.copy_action).2
  exact prefixPath.trans (new_residual_events ctx)

theorem actual_cut_not_marked (ctx : Context Key) :
    ¬ Marked (actualCut ctx).branch
      ((actualCut ctx).beforeWord ++ [.push (actualCut ctx).branch]) :=
  NativeLamMarkedNotGuarded.first_cut_not_marked false

/-- Both concrete residual words consume the first request's false bit;
the later true push/pop pair has zero net effect on the older stack. -/
theorem residual_runs (tail : List Bool) :
    run oldResidual (false::tail) = some tail ∧
    run newResidual (false::tail) = some tail := ⟨rfl,rfl⟩

theorem new_full_balanced : Balanced newFullWord := rfl

/-- Full-path restoration follows after prefix/suffix cancellation even
though the first cut itself is not a marked restoration block. -/
theorem full_runs (stack : List Bool) :
    run NativeLamMarkedNotGuarded.fullWord stack = some stack ∧
    run newFullWord stack = some stack :=
  ⟨NativeLamMarkedNotGuarded.full_balanced.run stack,new_full_balanced.run stack⟩

/-- The two actual body continuations agree by erasing only idle events;
the retained stack conclusion comes from their Events effects. -/
theorem residual_stack_eq (ctx : Context Key) :
    (terminalPoint ctx).cursor.2 (some requestKey) =
      (newTerminal ctx).cursor.2 (some requestKey) :=
  (old_residual_events ctx).stack_eq_of_erase_idle (new_residual_events ctx) rfl rfl

/-- Instantiate the cut residual theorem on the physical post-copy body
path. The first cut is not Marked, but its residual consumes the new marker. -/
theorem cut_residual_stack_eq (ctx : Context Key) :
    (newTerminal ctx).cursor.2 (labelKey s3 f3.negativeId .dupNeg) =
      (terminalPoint ctx).cursor.2 (labelKey s3 f3.negativeId .dupNeg) := by
  apply (actualCut ctx).body_suffix_stack_eq_of_run_eq
    (oldRest := oldResidual) (newRest := newResidual) rfl
  · have key : labelKey s3 f3.negativeId .dupNeg = some requestKey := rfl
    simpa only [key] using new_residual_events ctx
  · exact NativeLamRequestResidual.run_eq_of_erase_idle rfl _

/-- This resident is an actual lambda in the pre-copy net, not an assumed
lexical owner outside the compiled execution. -/
theorem binder_resident : (9,Tag.lam) ∈ s3.net.nodes := by decide +kernel

/-- Repeated old owner 6 has two different legal dynamic partners. The
middle frame is retained, with residency and both active-pair exclusions. -/
theorem frames_valid : NativeLamDynamicFrames.Valid s3 f3
    NativeLamFramePositions.deltaKFrames := by
  apply NativeLamDynamicFrames.Valid.cons
    (show NativeLamDynamicFrames.Pairing s3 f3 6 13 from .copied true)
  apply NativeLamDynamicFrames.Valid.cons
    (NativeLamDynamicFrames.Pairing.kept binder_resident (by decide +kernel) (by decide +kernel))
  exact NativeLamDynamicFrames.Valid.cons
    (show NativeLamDynamicFrames.Pairing s3 f3 6 12 from .copied false)
    NativeLamDynamicFrames.Valid.nil

/-- Actual firing and allocator freshness justify retained-binder positional
membership. This does not assume an index equality or a global owner map. -/
theorem retained_positions : positions [6,9,6] 9 = positions [13,9,12] 9 := by
  have selected := NativeLamDynamicFrames.retained_query
    NativeLamFrontCopyWitness.fire3 NativeLamFrontCopyWitness.copy_action
    frames_valid binder_resident (by decide +kernel) (by decide +kernel)
  exact NativeLamFramePositions.positions_eq selected

/-- Old repeated owner 6 becomes two distinct new owners, while the queried
retained binder 9 stays at the same single lexical position 1. -/
theorem terminal_scopes :
    positions [6,9,6] 9 = [1] ∧ positions [13,9,12] 9 = [1] := by
  have old := NativeLamRequestRevisitWitness.terminal_environment.2
  exact ⟨old,retained_positions.symm.trans old⟩

theorem terminal_reads (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 1 [6,9,6] ctx (.port 10 2) = some (.var 1) ∧
    rawRead s4.net (labelKey s4) 1 [13,9,12] ctx (.port 10 2) = some (.var 1) := by
  refine ⟨NativeLamRequestRevisitWitness.terminal_read ctx,?_⟩
  simp only [rawRead,NativeBalancedFanRead.decode.eq_2,
    NativeLamFrontCopyWitness.terminal_binder,terminal_scopes.2]

/-- The old unary path uses the same actual moves as old_residual_events. -/
theorem old_spine (ctx : Context Key) :
    Spine (rawMove s3.net (labelKey s3)) (rootPoint ctx) [6,9,6] (terminalPoint ctx) := by
  refine .follow (ctx := ctx) (e := .port 0 0) rfl ?_
  refine .follow (first_request ctx) ?_
  refine .lam (owners := [6,9]) (request_owner _) ?_
  refine .follow (old_pop false ctx) ?_
  refine .lam (owners := [6]) (other_owner ctx) ?_
  refine .follow (second_request ctx) ?_
  refine .lam (owners := []) (request_owner _) ?_
  exact .follow (old_pop true ctx) .refl

/-- The new unary path contains the two copied owners and retained owner 9,
with the concrete push/pop continuation, and assumes no new read. -/
theorem new_spine (ctx : Context Key) :
    Spine (rawMove s4.net (labelKey s4)) (rootPoint ctx) [13,9,12] (newTerminal ctx) := by
  refine .follow (NativeLamFrontCopyWitness.boundary ctx) ?_
  refine .lam (owners := [13,9]) (NativeLamFrontCopyWitness.first_owner ctx) ?_
  refine .follow (NativeLamFrontCopyWitness.body_enter false ctx) ?_
  refine .follow (NativeLamFrontCopyWitness.dispatch false ctx) ?_
  refine .lam (owners := [13]) (NativeLamFrontCopyWitness.middle_owner ctx) ?_
  refine .lam (owners := []) (NativeLamFrontCopyWitness.second_owner ctx) ?_
  refine .follow (NativeLamFrontCopyWitness.body_enter true ctx) ?_
  exact .follow (NativeLamFrontCopyWitness.dispatch true ctx) .refl

/-- Actual old success transfers through the two finite paths. The terminal
scope equality is derived from actual legal frames and the real copy fire;
no new read, checker or marked-prefix premise is supplied. -/
theorem root_forward (ctx : Context Key)
    (hit : rawRead s3.net (labelKey s3) fuel [] ctx (.pin 0) = some term) :
    ∃ fuel', rawRead s4.net (labelKey s4) fuel' [] ctx (.pin 0) = some term := by
  exact NativeLamResidualSpine.retained_forward
    NativeLamFrontCopyWitness.fire3 NativeLamFrontCopyWitness.copy_action
    (old_spine ctx) (new_spine ctx) rfl rfl rfl frames_valid binder_resident
    (by decide +kernel) (by decide +kernel)
    (NativeLamRequestRevisitWitness.terminal_binder ctx)
    (NativeLamFrontCopyWitness.terminal_binder ctx) hit

/-- The complete new root read is obtained through the retained-frame
Spine.forward wrapper, independently of the previous dynamic Check proof. -/
theorem root_read_regression (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 9 [] ctx (.pin 0) = some value ∧
    ∃ fuel, rawRead s4.net (labelKey s4) fuel [] ctx (.pin 0) = some value :=
  ⟨NativeLamRequestRevisitWitness.boundary_read ctx,
    root_forward ctx (NativeLamRequestRevisitWitness.boundary_read ctx)⟩

end S8S10.PortOrigin.NativeLamDeltaKResidual
