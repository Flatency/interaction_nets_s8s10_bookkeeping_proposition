import S8S10.NativeLamChainWitness
import S8S10.NativeLamNonfrontPath
import S8S10.NativeLamReadTrace

/-! A fixed compiled δ K prefix with a genuinely revisited copy request.
The request is a propagated front (front=true). This does not refute a
non-front-only avoidance theorem, and makes no claim about a subsequent copy. -/
namespace S8S10.PortOrigin.NativeLamRequestRevisitWitness

open NativeLamChainWitness (oracle source advance s0 s1 s2 f0 f1 fire0 fire1 closed)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeBalancedFanRead (rawMove rawRead positions setStack)
open FanContext (Context push)

abbrev Key := Option ForkKey

def f2 := frameOf oracle s2 8 3 .lam .app
def s3 := advance s2 8 3 .lam .app

theorem fire2 : RefFire oracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem pre3 : Schedule.Steps (RefStep oracle) 3 (refInit (fun _ => true) source) s3 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ .nil))

theorem closed_reachable : source.Closed ∧
    Schedule.Steps (RefStep oracle) 3 (refInit (fun _ => true) source) s3 :=
  ⟨closed,pre3⟩

/-- The target event is already active; it is not executed in this example. -/
theorem active_request : ActiveAt nativeSignature s3.net 6 11 .lam .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel

def requestKey : ForkKey := .input (.site [.fn] (.fork []))
def requestTree : TotalProducerHistory.Tree CompiledSiteNames.Name :=
  .output f1.action 3 (.input (.site [.arg] .syntax))
    (.input (.site [.fn] (.fork [])))

/-- The key is decoded from the actual retained producer history. -/
theorem request_record : record s3 11 .dupNeg = some requestTree := rfl

theorem request_front : fork requestTree = some (requestKey,true) := rfl

theorem real_keys : labelKey s3 11 .dupNeg = some requestKey ∧
    labelKey s3 10 .dupPos = some requestKey := ⟨rfl,rfl⟩

/-- Actual mates along the fixed path, including both entrances to request 11. -/
theorem path_mates :
    Readback.mate s3.net (.port 0 0) = some (.port 11 1) ∧
    Readback.mate s3.net (.port 11 0) = some (.port 6 0) ∧
    Readback.mate s3.net (.port 6 2) = some (.port 10 0) ∧
    Readback.mate s3.net (.port 10 1) = some (.port 9 0) ∧
    Readback.mate s3.net (.port 9 2) = some (.port 11 2) ∧
    Readback.mate s3.net (.port 10 2) = some (.port 9 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev move := rawMove s3.net (labelKey s3)

theorem first_request (ctx : Context Key) :
    move (.port 0 0) ctx = (.follow (.port 11 0),push (some requestKey) false ctx) := rfl

theorem request_owner (ctx : Context Key) :
    move (.port 11 0) ctx = (.abstraction 6,ctx) := rfl

theorem first_dispatch (ctx : Context Key) :
    move (.port 6 2) (push (some requestKey) false ctx) =
      (.follow (.port 10 1),setStack (push (some requestKey) false ctx) (some requestKey) (ctx (some requestKey))) := rfl

theorem other_owner (ctx : Context Key) :
    move (.port 10 1) ctx = (.abstraction 9,ctx) := rfl

theorem second_request (ctx : Context Key) :
    move (.port 9 2) ctx = (.follow (.port 11 0),push (some requestKey) true ctx) := rfl

theorem second_dispatch (ctx : Context Key) :
    move (.port 6 2) (push (some requestKey) true ctx) =
      (.follow (.port 10 2),setStack (push (some requestKey) true ctx) (some requestKey) (ctx (some requestKey))) := rfl

theorem terminal_binder (ctx : Context Key) : move (.port 10 2) ctx = (.binder 9,ctx) := rfl

def value : Term := .lam (.lam (.lam (.var 1)))

/-- The actual source root has its ordinary demand wrapper. The internal
root socket takes eight layers; the public boundary pin takes one more. -/
theorem root_read (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 8 [] ctx (.port 0 0) = some value := rfl

theorem boundary_read (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 9 [] ctx (.pin 0) = some value := rfl

/-- The repeated owner 6 is not the owner queried by the final binder. -/
theorem terminal_environment : positions [6,9,6] 6 = [0,2] ∧ positions [6,9,6] 9 = [1] :=
  ⟨rfl,rfl⟩

theorem terminal_read (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 1 [6,9,6] ctx (.port 10 2) = some (.var 1) := rfl


open NativeLamReadTrace (Trace)
open NativeRelationalRead (Point)

private theorem pop_push (b : Bool) (ctx : Context Key) :
    setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey)) = ctx := by
  funext k
  by_cases h : k = some requestKey <;> simp [setStack,push,h]

private theorem dispatch (b : Bool) (ctx : Context Key) :
    move (.port 6 2) (push (some requestKey) b ctx) =
      (.follow (.port 10 (if b then 2 else 1)),ctx) := by
  cases b
  · simpa only [pop_push] using first_dispatch ctx
  · simpa only [pop_push] using second_dispatch ctx

def rootPoint (ctx : Context Key) : Point Key := ⟨[],(.pin 0,ctx)⟩
def firstPoint (ctx : Context Key) : Point Key := ⟨[],(.port 0 0,ctx)⟩
def secondPoint (ctx : Context Key) : Point Key := ⟨[9,6],(.port 9 2,ctx)⟩
def terminalPoint (ctx : Context Key) : Point Key := ⟨[6,9,6],(.port 10 2,ctx)⟩

theorem to_first_request (ctx : Context Key) :
    Trace move (rootPoint ctx) [] (firstPoint ctx) :=
  .follow (ctx := ctx) (e := .port 0 0) rfl .refl

/-- This is actual recursive descent from the public boundary, not a
separately chosen local context at the second request entrance. -/
theorem to_second_request (ctx : Context Key) :
    Trace move (rootPoint ctx) [9,6] (secondPoint ctx) := by
  refine .follow (ctx := ctx) (e := .port 0 0) rfl ?_
  refine .follow (first_request ctx) ?_
  refine .lam (owners := [9]) (request_owner _) ?_
  refine .follow (dispatch false ctx) ?_
  exact .lam (owners := []) (other_owner ctx) .refl

/-- A single actual descent joins the two request inspections. -/
theorem between_requests (ctx : Context Key) :
    Trace move (firstPoint ctx) [9,6] (secondPoint ctx) := by
  refine .follow (first_request ctx) ?_
  refine .lam (owners := [9]) (request_owner _) ?_
  refine .follow (dispatch false ctx) ?_
  exact .lam (owners := []) (other_owner ctx) .refl

/-- The two distinct cursors inspect the same physical request, at its two
auxiliaries, and the second cursor is reached by the real executable moves. -/
theorem request_revisited (ctx : Context Key) :
    Trace move (rootPoint ctx) [] (firstPoint ctx) ∧
    Trace move (firstPoint ctx) [9,6] (secondPoint ctx) ∧
    Readback.mate s3.net (firstPoint ctx).cursor.1 = some (.port 11 1) ∧
    Readback.mate s3.net (secondPoint ctx).cursor.1 = some (.port 11 2) :=
  ⟨to_first_request ctx,between_requests ctx,rfl,rfl⟩

/-- Repeated owner 6 is introduced by two actual abstraction layers. -/
theorem owner_trace (ctx : Context Key) :
    Trace move (rootPoint ctx) [6,9,6] (terminalPoint ctx) := by
  refine .follow (ctx := ctx) (e := .port 0 0) rfl ?_
  refine .follow (first_request ctx) ?_
  refine .lam (owners := [6,9]) (request_owner _) ?_
  refine .follow (dispatch false ctx) ?_
  refine .lam (owners := [6]) (other_owner ctx) ?_
  refine .follow (second_request ctx) ?_
  refine .lam (owners := []) (request_owner _) ?_
  exact .follow (dispatch true ctx) .refl

theorem repeated_owner : 6 ∈ ([6,9,6] : List Nat) ∧
    ([6,9,6] : List Nat).count 6 = 2 ∧ ([6,9,6] : List Nat).count 9 = 1 := by decide

/-- Full root success coexists with the derived repeated-owner word. -/
theorem successful_repeated_owner (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 9 [] ctx (.pin 0) = some value ∧
    Trace move (rootPoint ctx) [6,9,6] (terminalPoint ctx) ∧
    ¬ [6,9,6].Nodup :=
  ⟨boundary_read ctx,owner_trace ctx,by decide⟩

end S8S10.PortOrigin.NativeLamRequestRevisitWitness
