import S8S10.NativeLamPendingOverlapWitness
import S8S10.NativeLamReadTraceCompose

/-! Empty-request-stack boundary of the fixed alternative-COMM fixture.
A mandatory actual argument descent reaches the second positive fan with
no bit available. This is an all-fuel raw-reader result for that physical
reference-oracle event; no public D0 permission for the COMM is assumed. -/
namespace S8S10.PortOrigin.NativeLamOverlapEmptyRoot

open NativeLamPendingOverlapWitness (Key after move q outer_pop outer_application intermediate_lambda)
open NativeLamBalancedFrontWitness (s5 operand)
open NativeBalancedFanRead (rawRead action)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point read)
open NativeLamReadTrace (Trace)
open FanContext (Context push)

def rootPoint (ctx : Context Key) : Point Key := ⟨[],(.pin 0,ctx)⟩
def singleBody (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[6,10+b.toNat],(.port 6 2,push q b ctx)⟩
def blockedPoint (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port (18+b.toNat) 2,ctx)⟩
abbrev emptyContext : Context Key := NativeLamPendingFrontWitness.emptyContext

/-- The real public entrance contributes only b, with the original input
context as tail; an extra c is not manufactured by this root prefix. -/
theorem root_to_single_body (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [6,10+b.toNat] (singleBody b ctx) := by
  refine .follow (e := .port 0 0) (ctx := ctx) rfl ?_
  cases b
  · refine .app_fn rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl
  · refine .app_arg rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl

/-- The first pop removes b. APP.arg and its lambda preserve the remaining
context, so the second positive inspection receives exactly the root input. -/
theorem root_to_blocked (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [18+b.toNat,6,10+b.toNat] (blockedPoint b ctx) :=
  (root_to_single_body b ctx).trans
    (.follow (outer_pop b ctx)
      (.app_arg (outer_application b ctx) (.lam (owners := []) (intermediate_lambda b ctx) .refl)))

/-- The actual newly installed positive fan inspects the same request key.
With that stack empty there is no recursive child to the overlap point. -/
theorem blocked_layer (b : Bool) (ctx : Context Key) (empty : ctx q = []) :
    move (.port (18+b.toNat) 2) ctx = (.stuck,ctx) := by
  have actual : move (.port (18+b.toNat) 2) ctx =
      action (some (.dupPos,q)) (28+b.toNat) 0 ctx := by cases b <;> rfl
  rw [actual]
  simp only [action,empty]

/-- No fuel succeeds at the blocked point. Zero fuel and a successor fuel
are the two defining cases of decode, not a bounded evaluation experiment. -/
theorem blocked_read (b : Bool) (ctx : Context Key) (empty : ctx q = []) (fuel : Nat) :
    read move fuel (blockedPoint b ctx) = none := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    change rawRead after.net (labelKey after) (fuel+1)
      [18+b.toNat,6,10+b.toNat] ctx (.port (18+b.toNat) 2) = none
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,blocked_layer b ctx empty]

/-- A complete successful root read would make every actual recursive
child readable. One mandatory argument path is blocked for every fuel,
so the whole root fails for every fuel, even with arbitrary other keys. -/
theorem root_fails_when_q_empty (ctx : Context Key) (empty : ctx q = []) (fuel : Nat) :
    rawRead after.net (labelKey after) fuel [] ctx (.pin 0) = none := by
  cases hit : rawRead after.net (labelKey after) fuel [] ctx (.pin 0) with
  | none => rfl
  | some term =>
    obtain ⟨remaining,body,success⟩ := (root_to_blocked false ctx).readable hit
    rw [blocked_read false ctx empty remaining] at success
    cases success

/-- The old s5 empty-context root succeeds, while the physical after graph
of the explicitly chosen COMM has no successful empty-root fuel. This is
not a claim that this COMM is available under the public D0 rule. -/
theorem empty_root_boundary :
    rawRead s5.net (labelKey s5) 13 [] emptyContext (.pin 0) = some (.app operand operand) ∧
    ∀ fuel, rawRead after.net (labelKey after) fuel [] emptyContext (.pin 0) = none :=
  ⟨NativeLamBalancedFrontWitness.root_read emptyContext,
    fun fuel => root_fails_when_q_empty emptyContext rfl fuel⟩

end S8S10.PortOrigin.NativeLamOverlapEmptyRoot
