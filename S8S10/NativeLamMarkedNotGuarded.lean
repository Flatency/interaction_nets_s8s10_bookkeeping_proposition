import S8S10.NativeLamFrontCopyWitness
import S8S10.NativeLamGuardedLexical

/-! The fixed reachable delta-K example separates a globally marked event
word from a guarded prefix. Whole-path success and balance neither avoid
the active pair nor certify the prefix ending at its first request push. -/
namespace S8S10.PortOrigin.NativeLamMarkedNotGuarded

open NativeLamRequestRevisitWitness (s3 requestKey value move rootPoint firstPoint terminalPoint
  first_request request_owner first_dispatch other_owner second_request second_dispatch boundary_read)
open NativeLamFrontCopyWitness (f3)
open NativeRetainedFanNames (labelKey)
open NativeBalancedFanRead (rawRead setStack)
open NativeLamFanEvents (Event eventAt)
open NativeLamFanTrace (Events)
open NativeLamFanWord (Balanced Marked)
open NativeLamEventSurvival (Guarded)
open FanContext (Context push)

abbrev Key := Option LampingReadbackConstruction.ForkKey

def fullWord : List Event :=
  [.idle,.push false,.idle,.pop,.idle,.push true,.idle,.pop]

private theorem pop_push (b : Bool) (ctx : Context Key) :
    setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey)) = ctx := by
  funext key
  by_cases same : key = some requestKey <;> simp [setStack,push,same]

private theorem dispatch (b : Bool) (ctx : Context Key) :
    move (.port 6 2) (push (some requestKey) b ctx) =
      (.follow (.port 10 (if b then 2 else 1)),ctx) := by
  cases b
  · simpa only [pop_push] using first_dispatch ctx
  · simpa only [pop_push] using second_dispatch ctx

/-- All eight events are extracted from the actual root-to-binder moves.
The terminal queried binder is 9; owner 6 was entered twice. -/
theorem full_events (ctx : Context Key) :
    Events s3.net (labelKey s3) (some requestKey)
      (rootPoint ctx) [6,9,6] fullWord (terminalPoint ctx) := by
  refine .follow (ctx := ctx) (e := .port 0 0) rfl ?_
  refine .follow (first_request ctx) ?_
  refine .lam (owners := [6,9]) (request_owner _) ?_
  refine .follow (dispatch false ctx) ?_
  refine .lam (owners := [6]) (other_owner ctx) ?_
  refine .follow (second_request ctx) ?_
  refine .lam (owners := []) (request_owner _) ?_
  exact .follow (dispatch true ctx) .refl

theorem full_balanced : Balanced fullWord := rfl

theorem full_marked (b : Bool) : Marked b fullWord := .balanced full_balanced

/-- Any Guarded proof would exclude old owner 6 from the entered word,
contrary to the two actual lambda-6 entries in this same physical path. -/
theorem full_not_guarded (ctx : Context Key) :
    ¬ Guarded s3 f3 (some requestKey) (rootPoint ctx) [6,9,6] fullWord (terminalPoint ctx) := by
  intro guarded
  have absent := guarded.owners_away.1
  change 6 ∉ ([6,9,6] : List Nat) at absent
  exact absent (by simp)

/-- This is a real successful root read, not a detached event-word example. -/
theorem successful_marked_not_guarded (b : Bool) (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 9 [] ctx (.pin 0) = some value ∧
    Events s3.net (labelKey s3) (some requestKey)
      (rootPoint ctx) [6,9,6] fullWord (terminalPoint ctx) ∧
    Marked b fullWord ∧
    ¬ Guarded s3 f3 (some requestKey) (rootPoint ctx) [6,9,6] fullWord (terminalPoint ctx) :=
  ⟨boundary_read ctx,full_events ctx,full_marked b,full_not_guarded ctx⟩

/-- The first ordinary demand hop really is guarded. Its endpoint then
inspects request 11 auxiliary 1, whose next event is push false. -/
theorem first_prefix_guarded (ctx : Context Key) :
    Guarded s3 f3 (some requestKey) (rootPoint ctx) [] [.idle] (firstPoint ctx) := by
  have clear : NativeLamEventSurvival.Clear s3 f3 (.pin 0) :=
    ⟨trivial,0,1,.nfrcNeg,rfl,rfl,by decide,by decide⟩
  exact .follow (ctx := ctx) (e := .port 0 0) clear rfl .refl

theorem first_request_event :
    Readback.mate s3.net (.port 0 0) = some (.port 11 1) ∧
    eventAt s3.net (labelKey s3) (some requestKey) (.port 0 0) = .push false := ⟨rfl,rfl⟩

/-- Whole-word Marked does not imply the structural certificate required
at the first request cut. This short prefix adds a stack element. -/
theorem first_cut_not_marked (b : Bool) : ¬ Marked b [.idle,.push false] := by
  intro marked
  have execution := marked.run []
  change some [false,b] = some [b] at execution
  cases b <;> cases execution

end S8S10.PortOrigin.NativeLamMarkedNotGuarded
