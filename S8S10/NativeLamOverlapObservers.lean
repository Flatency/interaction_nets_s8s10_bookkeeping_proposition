import S8S10.NativeLamOverlapEmptyRoot

/-! Observer-sensitive boundary of the fixed alternative-COMM graph.
A single outer branch is readable exactly when its incoming request bit
matches that branch. The whole APP observes both branches under the same
context, so no extra input stack can make the complete root readable.
This concerns the explicit reference COMM, not public D0 authorization. -/
namespace S8S10.PortOrigin.NativeLamOverlapObservers

open NativeLamPendingOverlapWitness (Key after move q)
open NativeLamBalancedFrontWitness (s5 operand)
open NativeBalancedFanRead (rawRead setStack)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point read)
open NativeLamReadTrace (Trace)
open NativeLamOverlapEmptyRoot (rootPoint blockedPoint)
open FanContext (Context push)

def branchPoint (b : Bool) (ctx : Context Key) : Point Key := ⟨[],(.port 3 b.toNat,ctx)⟩
def functionPoint (b c : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port (22+c.toNat) 0,push q b ctx)⟩

private theorem branch_lambda (b : Bool) (ctx : Context Key) :
    move (.port 3 b.toNat) ctx = (.abstraction (10+b.toNat),ctx) := by cases b <;> rfl
private theorem request_enter (b : Bool) (ctx : Context Key) :
    move (.port (10+b.toNat) 2) ctx = (.follow (.port 13 0),push q b ctx) := by cases b <;> rfl
private theorem copied_enter (ctx : Context Key) : move (.port 13 0) ctx = (.abstraction 6,ctx) := rfl

/-- The actual outer APP requires both descendants, with identical input
contexts; no function result passes an edited stack into the argument. -/
theorem root_to_branch (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [] (branchPoint b ctx) := by
  refine .follow (e := .port 0 0) (ctx := ctx) rfl ?_
  cases b
  · exact .app_fn rfl .refl
  · exact .app_arg rfl .refl

private theorem branch_to_blocked (b : Bool) (ctx : Context Key) :
    Trace move (branchPoint b ctx) [18+b.toNat,6,10+b.toNat] (blockedPoint b ctx) :=
  .lam (owners := [18+b.toNat,6]) (branch_lambda b ctx)
    (.follow (request_enter b ctx)
      (.lam (owners := [18+b.toNat]) (copied_enter _)
        (.follow (NativeLamPendingOverlapWitness.outer_pop b ctx)
          (.app_arg (NativeLamPendingOverlapWitness.outer_application b ctx)
            (.lam (owners := []) (NativeLamPendingOverlapWitness.intermediate_lambda b ctx) .refl)))))

private theorem branch_empty_fails (b : Bool) (ctx : Context Key)
    (empty : ctx q = []) (fuel : Nat) :
    rawRead after.net (labelKey after) fuel [] ctx (.port 3 b.toNat) = none := by
  cases hit : rawRead after.net (labelKey after) fuel [] ctx (.port 3 b.toNat) with
  | none => rfl
  | some term =>
    obtain ⟨remaining,body,seen⟩ := (branch_to_blocked b ctx).readable hit
    rw [NativeLamOverlapEmptyRoot.blocked_read b ctx empty remaining] at seen
    cases seen

/-- The added observer bit c selects the retained inner function binder
18+c, while lexical entry still selected lambda 18+b. This is a real fn
child of the full branch, not just the copied-binder argument path. -/
theorem branch_to_function (b c : Bool) (ctx : Context Key) :
    Trace move (branchPoint b (push q c ctx)) [18+b.toNat,6,10+b.toNat] (functionPoint b c ctx) :=
  .lam (owners := [18+b.toNat,6]) (branch_lambda b _)
    (.follow (request_enter b _)
      (.lam (owners := [18+b.toNat]) (copied_enter _)
        (.follow (NativeLamPendingOverlapWitness.outer_pop b (push q c ctx))
          (.app_arg (NativeLamPendingOverlapWitness.outer_application b (push q c ctx))
            (.lam (owners := []) (NativeLamPendingOverlapWitness.intermediate_lambda b (push q c ctx))
              (.follow (NativeLamPendingOverlapWitness.inner_pop b c ctx)
                (.follow (NativeLamPendingOverlapWitness.grid_push b c ctx)
                  (.app_fn (NativeLamPendingOverlapWitness.inner_application c (push q b ctx)) .refl))))))))

/-- A different extra bit makes that necessary retained function child
unreadable at every fuel, independently of the older request-stack tail. -/
theorem branch_mismatch_fails (b c : Bool) (different : b ≠ c)
    (ctx : Context Key) (fuel : Nat) :
    rawRead after.net (labelKey after) fuel [] (push q c ctx) (.port 3 b.toNat) = none := by
  cases hit : rawRead after.net (labelKey after) fuel [] (push q c ctx) (.port 3 b.toNat) with
  | none => rfl
  | some term =>
    obtain ⟨remaining,body,seen⟩ := (branch_to_function b c ctx).readable hit
    have failed := NativeLamPendingOverlapWitness.different_bit_function_fails b c different
      (push q b ctx) remaining
    change rawRead after.net (labelKey after) remaining [18+b.toNat,6,10+b.toNat]
      (push q b ctx) (.port (22+c.toNat) 0) = some body at seen
    rw [failed] at seen
    cases seen

/-- Matching bits suffice for the entire selected branch. The body result
is reused from the actual equal-bit read, then its two lambdas are restored. -/
theorem branch_matching_read (b : Bool) (ctx : Context Key) :
    rawRead after.net (labelKey after) 11 [] (push q b ctx) (.port 3 b.toNat) = some operand := by
  have body := NativeLamPendingOverlapWitness.equal_bit_body_read b ctx
  have wrapped := congrArg (fun result : Option Term => (result.map Term.lam).map Term.lam) body
  cases b <;> exact wrapped

/-- Any successful term at this observer requires exactly its own input
bit. Empty stacks and the other bit are ruled out for all fuels. -/
theorem branch_success_head (b : Bool) (ctx : Context Key)
    (hit : rawRead after.net (labelKey after) fuel [] ctx (.port 3 b.toNat) = some term) :
    (ctx q).head? = some b := by
  cases stack : ctx q with
  | nil =>
    rw [branch_empty_fails b ctx stack fuel] at hit
    cases hit
  | cons c tail =>
    by_cases same : c = b
    · subst c
      rfl
    · have restored := NativeLamFanStack.push_setStack_of_cons stack
      have failed := branch_mismatch_fails b c (Ne.symm same) (setStack ctx q tail) fuel
      rw [restored] at failed
      rw [failed] at hit
      cases hit

/-- Exact arbitrary-context readability condition for each complete branch.
Only the first bit matters; all older stacks and other keys are arbitrary. -/
theorem branch_readable_iff (b : Bool) (ctx : Context Key) :
    (∃ fuel, rawRead after.net (labelKey after) fuel [] ctx (.port 3 b.toNat) = some operand) ↔
      (ctx q).head? = some b := by
  constructor
  · rintro ⟨fuel,hit⟩
    exact branch_success_head b ctx hit
  · intro head
    cases stack : ctx q with
    | nil => simp only [stack,List.head?_nil] at head; cases head
    | cons c tail =>
      have same : c = b := Option.some.inj (by simpa only [stack,List.head?_cons] using head)
      subst c
      have restored := NativeLamFanStack.push_setStack_of_cons stack
      refine ⟨11,?_⟩
      simpa only [restored] using branch_matching_read b (setStack ctx q tail)

/-- Both real outer APP children observe the same incoming context. Their
necessary heads are opposite, so no input context and no fuel succeeds. -/
theorem root_fails_all_contexts (ctx : Context Key) (fuel : Nat) :
    rawRead after.net (labelKey after) fuel [] ctx (.pin 0) = none := by
  cases hit : rawRead after.net (labelKey after) fuel [] ctx (.pin 0) with
  | none => rfl
  | some term =>
    obtain ⟨leftFuel,leftTerm,left⟩ := (root_to_branch false ctx).readable hit
    obtain ⟨rightFuel,rightTerm,right⟩ := (root_to_branch true ctx).readable hit
    have leftHead := branch_success_head false ctx left
    have rightHead := branch_success_head true ctx right
    have impossible := leftHead.symm.trans rightHead
    cases impossible

/-- The good s5 root is readable for every context. Supplying an extra bit
can repair one alternative-COMM branch, but cannot repair the complete root.
No public-rule permission for that alternative event follows from this fact. -/
theorem good_bad_root_boundary (ctx : Context Key) :
    rawRead s5.net (labelKey s5) 13 [] ctx (.pin 0) = some (.app operand operand) ∧
    ∀ fuel, rawRead after.net (labelKey after) fuel [] ctx (.pin 0) = none :=
  ⟨NativeLamBalancedFrontWitness.root_read ctx,root_fails_all_contexts ctx⟩

end S8S10.PortOrigin.NativeLamOverlapObservers
