import S8S10.NativeLamRequestNoRevisit
import S8S10.NativeLamNonfrontWitness

/-! A positive consumer of request avoidance at an actual copied-binder
return in the compiled delta-delta example. No node exclusion, source-key
inequality, Body or Shape certificate is supplied to the general theorem. -/
namespace S8S10.PortOrigin.NativeLamRequestReturnWitness

open NativeLamFanBodyWitness (s1 f1 closed pre fire1 copy_action)
open NativeLamNonfrontWitness (requestKey request_record)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open NativeBalancedFanRead (rawMove)
open NativeRelationalRead (Point step read)
open NativeLamReadTrace (Trace)
open NativeLamNonfrontPath (Path)
open FanContext (Context push)

abbrev Key := Option ForkKey
abbrev move := rawMove s1.net (labelKey s1)

def bodyPoint (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[5],(.port 5 2,push (labelKey s1 4 .dupNeg) b ctx)⟩

def terminalPoint (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[5],(.port 7 0,push (labelKey s1 7 .dupNeg) false
    (push (labelKey s1 4 .dupNeg) b ctx))⟩

/-- The actual function child of the old application traverses the retained
negative fan and arrives at the copied lambda's own binder. -/
theorem body_trace (b : Bool) (ctx : Context Key) :
    Trace move (bodyPoint b ctx) [] (terminalPoint b ctx) :=
  .app_fn rfl (.follow rfl .refl)

/-- Complete old body success is computed before invoking the general
path theorem, uniformly in the incoming context and selected branch. -/
theorem body_read (b : Bool) (ctx : Context Key) :
    read move 3 (bodyPoint b ctx) = some (.app (.var 0) (.var 0)) := rfl

/-- The endpoint really exposes owner 5, rather than an unrelated binder. -/
theorem terminal_layer (b : Bool) (ctx : Context Key) :
    step move (terminalPoint b ctx) = (.binder 5,(terminalPoint b ctx).cursor.2) := rfl

/-- Request avoidance is derived from actual complete read success and the
terminal owner's binder. No per-step away evidence is supplied by this example. -/
theorem automatic_avoidance (b : Bool) (ctx : Context Key) :
    Path s1 f1.negativeId (bodyPoint b ctx).cursor (terminalPoint b ctx).cursor :=
  NativeLamRequestNoRevisit.request_avoiding_of_readable_terminal fire1 copy_action
    (reference_compiled_wellFormed closed pre) (body_trace b ctx) rfl
    (body_read b ctx) (terminal_layer b ctx)

/-- The general reachable-return theorem recovers the selected request head
from its real non-front producer tree, without the old hand-built key-separation
or finite-body certificate. The complete original tail is retained. -/
theorem selected_request_head (b : Bool) (ctx : Context Key) :
    (terminalPoint b ctx).cursor.2 (some requestKey) = b :: ctx (some requestKey) :=
  NativeLamRequestNoRevisit.selected_at_binder (env := []) closed pre fire1 copy_action
    request_record rfl (body_trace b ctx) (body_read b ctx) (terminal_layer b ctx)

end S8S10.PortOrigin.NativeLamRequestReturnWitness
